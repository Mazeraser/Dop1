#include <iostream>
#include <fstream>
#include <vector>
#include <cmath>
#include <limits>
#include <algorithm>
#include <string>
#include <iomanip>
#include <sstream>

using namespace std;

const double INF = numeric_limits<double>::infinity();
const double EPS = 1e-9;

// =========================== Вспомогательные функции ===========================

double euclidean(double x1, double y1, double x2, double y2) {
    double dx = x1 - x2;
    double dy = y1 - y2;
    return sqrt(dx*dx + dy*dy);
}

bool pointOnSegment(double ax, double ay, double bx, double by, double px, double py) {
    double cross = (bx - ax) * (py - ay) - (by - ay) * (px - ax);
    if (fabs(cross) > EPS) return false;
    double dot = (px - ax) * (bx - ax) + (py - ay) * (by - ay);
    if (dot < -EPS) return false;
    double len2 = (bx - ax)*(bx - ax) + (by - ay)*(by - ay);
    if (dot - len2 > EPS) return false;
    return true;
}

bool hasIntermediatePoint(const vector<pair<double,double>>& points, int i, int j) {
    double x1 = points[i].first, y1 = points[i].second;
    double x2 = points[j].first, y2 = points[j].second;
    for (size_t k = 0; k < points.size(); ++k) {
        if (k == (size_t)i || k == (size_t)j) continue;
        double xk = points[k].first, yk = points[k].second;
        if (pointOnSegment(x1, y1, x2, y2, xk, yk))
            return true;
    }
    return false;
}

vector<int> dijkstra(const vector<vector<double>>& graph, int start, int end) {
    int n = graph.size();
    vector<double> dist(n, INF);
    vector<int> parent(n, -1);
    vector<bool> visited(n, false);
    dist[start] = 0;
    for (int i = 0; i < n; ++i) {
        int u = -1;
        double best = INF;
        for (int j = 0; j < n; ++j) {
            if (!visited[j] && dist[j] < best) {
                best = dist[j];
                u = j;
            }
        }
        if (u == -1 || u == end) break;
        visited[u] = true;
        for (int v = 0; v < n; ++v) {
            if (!visited[v] && graph[u][v] < INF) {
                double nd = dist[u] + graph[u][v];
                if (nd < dist[v] - EPS) {
                    dist[v] = nd;
                    parent[v] = u;
                }
            }
        }
    }
    vector<int> path;
    if (dist[end] >= INF/2) return path;
    for (int v = end; v != -1; v = parent[v])
        path.push_back(v);
    reverse(path.begin(), path.end());
    return path;
}

vector<vector<double>> floydWarshall(const vector<vector<double>>& graph) {
    int n = graph.size();
    vector<vector<double>> dist = graph;
    for (int i = 0; i < n; ++i) dist[i][i] = 0;
    for (int k = 0; k < n; ++k)
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (dist[i][k] < INF/2 && dist[k][j] < INF/2)
                    if (dist[i][k] + dist[k][j] < dist[i][j] - EPS)
                        dist[i][j] = dist[i][k] + dist[k][j];
    return dist;
}

pair<double,double> rotateVector(double x, double y, double angle) {
    double cosA = cos(angle);
    double sinA = sin(angle);
    return {x*cosA - y*sinA, x*sinA + y*cosA};
}

pair<double,double> pointFermat(pair<double,double> A, pair<double,double> B, pair<double,double> C) {
    double ax = A.first, ay = A.second;
    double bx = B.first, by = B.second;
    double cx = C.first, cy = C.second;

    auto angle = [](double x1, double y1, double x2, double y2) -> double {
        double dot = x1*x2 + y1*y2;
        double len1 = sqrt(x1*x1 + y1*y1);
        double len2 = sqrt(x2*x2 + y2*y2);
        return acos(dot / (len1*len2 + EPS));
    };

    double angA = angle(bx-ax, by-ay, cx-ax, cy-ay);
    double angB = angle(ax-bx, ay-by, cx-bx, cy-by);
    double angC = angle(ax-cx, ay-cy, bx-cx, by-cy);

    const double deg120 = 2.0 * M_PI / 3.0;
    if (angA >= deg120 - EPS) return A;
    if (angB >= deg120 - EPS) return B;
    if (angC >= deg120 - EPS) return C;

    double dx = bx - ax, dy = by - ay;
    double area = (bx-ax)*(cy-ay) - (by-ay)*(cx-ax);
    double angleRot = (area > 0) ? -M_PI/3.0 : M_PI/3.0;
    auto rot = rotateVector(dx, dy, angleRot);
    double dx_rot = rot.first, dy_rot = rot.second;
    double Dx = ax + dx/2.0 + dx_rot * (sqrt(3.0)/2.0);
    double Dy = ay + dy/2.0 + dy_rot * (sqrt(3.0)/2.0);

    dx = cx - ax; dy = cy - ay;
    angleRot = (area > 0) ? M_PI/3.0 : -M_PI/3.0;
    rot = rotateVector(dx, dy, angleRot);
    dx_rot = rot.first, dy_rot = rot.second;
    double Ex = ax + dx/2.0 + dx_rot * (sqrt(3.0)/2.0);
    double Ey = ay + dy/2.0 + dy_rot * (sqrt(3.0)/2.0);

    double x1 = C.first, y1 = C.second;
    double x2 = Dx, y2 = Dy;
    double x3 = B.first, y3 = B.second;
    double x4 = Ex, y4 = Ey;

    double denom = (x1-x2)*(y3-y4) - (y1-y2)*(x3-x4);
    if (fabs(denom) < EPS) return A;
    double t = ((x1-x3)*(y3-y4) - (y1-y3)*(x3-x4)) / denom;
    double Px = x1 + t*(x2-x1);
    double Py = y1 + t*(y2-y1);
    return {Px, Py};
}

// =========================== Функции чтения из файлов ===========================

vector<pair<double,double>> readPointsFromFile(const string& filename) {
    ifstream fin(filename);
    if (!fin) {
        cerr << "Ошибка: не удалось открыть файл " << filename << endl;
        return {};
    }
    int n;
    fin >> n;
    vector<pair<double,double>> points(n);
    for (int i = 0; i < n; ++i) {
        fin >> points[i].first >> points[i].second;
    }
    return points;
}

vector<vector<double>> readMatrixFromFile(const string& filename) {
    ifstream fin(filename);
    if (!fin) {
        cerr << "Ошибка: не удалось открыть файл " << filename << endl;
        return {};
    }
    int n;
    fin >> n;
    vector<vector<double>> mat(n, vector<double>(n));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            string token;
            fin >> token;
            if (token == "inf" || token == "INF")
                mat[i][j] = INF;
            else
                mat[i][j] = stod(token);
        }
    }
    return mat;
}

vector<double> readVectorFromFile(const string& filename) {
    ifstream fin(filename);
    if (!fin) {
        cerr << "Ошибка: не удалось открыть файл " << filename << endl;
        return {};
    }
    vector<double> vec;
    double val;
    while (fin >> val) {
        vec.push_back(val);
    }
    return vec;
}

struct InputA {
    vector<pair<double,double>> obstacles;
    pair<double,double> start, end;
    bool ok;
};

InputA readInputA(const string& filename) {
    InputA result;
    result.ok = false;
    ifstream fin(filename);
    if (!fin) {
        cerr << "Ошибка: не удалось открыть файл " << filename << endl;
        return result;
    }
    int n;
    fin >> n;
    result.obstacles.resize(n);
    for (int i = 0; i < n; ++i) {
        fin >> result.obstacles[i].first >> result.obstacles[i].second;
    }
    fin >> result.start.first >> result.start.second;
    fin >> result.end.first >> result.end.second;
    result.ok = true;
    return result;
}

// =========================== Алгоритмы ===========================

void algorithmA(const string& filename) {
    InputA data = readInputA(filename);
    if (!data.ok) return;

    // Все точки: препятствия + start + end
    vector<pair<double,double>> points = data.obstacles;
    points.push_back(data.start);
    points.push_back(data.end);
    int n = points.size();
    int startIdx = data.obstacles.size();
    int endIdx = data.obstacles.size() + 1;

    vector<vector<double>> graph(n, vector<double>(n, INF));
    for (int i = 0; i < n; ++i) {
        graph[i][i] = 0;
        for (int j = i+1; j < n; ++j) {
            if (!hasIntermediatePoint(points, i, j)) {
                double d = euclidean(points[i].first, points[i].second, points[j].first, points[j].second);
                graph[i][j] = graph[j][i] = d;
            }
        }
    }

    vector<int> path = dijkstra(graph, startIdx, endIdx);
    if (path.empty()) {
        cout << "Путь не найден!" << endl;
    } else {
        cout << "Оптимальный маршрут (координаты вершин ломаной):" << endl;
        for (int idx : path) {
            cout << fixed << setprecision(6) << "(" << points[idx].first << ", " << points[idx].second << ")" << endl;
        }
        double len = 0;
        for (size_t i = 1; i < path.size(); ++i) {
            len += euclidean(points[path[i-1]].first, points[path[i-1]].second,
                             points[path[i]].first, points[path[i]].second);
        }
        cout << "Длина пути: " << fixed << setprecision(6) << len << endl;
    }
}

void algorithmB(const string& matFile, const string& vecFile) {
    vector<vector<double>> D = readMatrixFromFile(matFile);
    if (D.empty()) return;
    vector<double> B = readVectorFromFile(vecFile);
    if (B.empty() || B.size() != D.size()) {
        cerr << "Ошибка: размерность вектора нагрузок не совпадает с размерностью матрицы" << endl;
        return;
    }
    int n = D.size();

    vector<vector<double>> R = floydWarshall(D);
    vector<double> W(n, 0.0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (R[i][j] < INF/2)
                W[i] += R[i][j] * B[j];
        }
    }
    int best = 0;
    for (int i = 1; i < n; ++i) {
        if (W[i] < W[best] - EPS) best = i;
    }
    cout << "Оптимальная вершина для размещения: " << best+1 << " (нумерация с 1)" << endl;
    cout << "Значение целевой функции (минисумма): " << fixed << setprecision(6) << W[best] << endl;
}

void algorithmC(const string& filename) {
    vector<vector<double>> D = readMatrixFromFile(filename);
    if (D.empty()) return;
    int n = D.size();

    for (int i = 0; i < n; ++i) {
        for (int j = i+1; j < n; ++j) {
            double w = min(D[i][j], D[j][i]);
            D[i][j] = D[j][i] = w;
        }
        D[i][i] = 0;
    }

    vector<vector<double>> dist = floydWarshall(D);

    vector<double> ecc(n, 0.0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (dist[i][j] > ecc[i] - EPS && dist[i][j] < INF/2)
                ecc[i] = dist[i][j];
        }
    }
    int centerVertex = 0;
    double centerValue = ecc[0];
    for (int i = 1; i < n; ++i) {
        if (ecc[i] < centerValue - EPS) {
            centerValue = ecc[i];
            centerVertex = i;
        }
    }
    cout << "\nЦентр графа (вершина): " << centerVertex+1 << " с эксцентриситетом " << fixed << setprecision(6) << centerValue << " (верхняя граница)" << endl;

    double bestValue = INF;
    int bestU = -1, bestV = -1;
    double bestX = 0.0;

    for (int u = 0; u < n; ++u) {
        for (int v = u+1; v < n; ++v) {
            double w = D[u][v];
            if (w >= INF/2) continue;

            vector<double> a(n), b(n);
            for (int i = 0; i < n; ++i) {
                a[i] = dist[u][i];
                b[i] = dist[v][i];
            }

            vector<double> candX = {0.0, w};
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    double x = (b[j] + w - a[i]) / 2.0;
                    if (x >= -EPS && x <= w+EPS) {
                        if (x < 0) x = 0;
                        if (x > w) x = w;
                        candX.push_back(x);
                    }
                }
            }
            candX.push_back(w/2.0);

            for (double x : candX) {
                double F = 0.0;
                for (int i = 0; i < n; ++i) {
                    double d = min(a[i] + x, b[i] + w - x);
                    if (d > F) F = d;
                }
                if (F < bestValue - EPS) {
                    bestValue = F;
                    bestU = u;
                    bestV = v;
                    bestX = x;
                }
            }
        }
    }

    if (bestU == -1) {
        cout << "Граф не содержит рёбер, абсолютный центр не определён." << endl;
    } else {
        cout << "Абсолютный центр находится на ребре (" << bestU+1 << ", " << bestV+1 << ")" << endl;
        cout << "Расстояние от вершины " << bestU+1 << ": " << fixed << setprecision(6) << bestX << endl;
        cout << "Расстояние от вершины " << bestV+1 << ": " << fixed << setprecision(6) << (D[bestU][bestV] - bestX) << endl;
        cout << "Значение функционала (минимакс): " << fixed << setprecision(6) << bestValue << endl;
    }
}

void algorithmD(const string& filename) {
    vector<pair<double,double>> points = readPointsFromFile(filename);
    if (points.empty()) return;
    int n = points.size();

    vector<vector<double>> distMat(n, vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i) {
        for (int j = i+1; j < n; ++j) {
            double d = euclidean(points[i].first, points[i].second, points[j].first, points[j].second);
            distMat[i][j] = distMat[j][i] = d;
        }
    }
    cout << "\nМатрица расстояний между заданными вершинами:" << endl;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            cout << fixed << setprecision(6) << distMat[i][j] << " ";
        }
        cout << endl;
    }

    cout << "\nТочки Торричелли-Ферма для троек вершин:" << endl;
    for (int i = 0; i < n; ++i) {
        for (int j = i+1; j < n; ++j) {
            for (int k = j+1; k < n; ++k) {
                auto p = pointFermat(points[i], points[j], points[k]);
                cout << "Тройка (" << i+1 << "," << j+1 << "," << k+1 << ") -> точка: ("
                     << fixed << setprecision(6) << p.first << ", " << p.second << ")" << endl;
            }
        }
    }
}

// =========================== Главное меню ===========================

int main() {
    cout << "Лабораторная работа №1 - Задачи коммуникации и размещения" << endl;
    cout << "Выберите алгоритм:" << endl;
    cout << "  a) Строительная трассировка (12 баллов)" << endl;
    cout << "  b) Поиск минисуммы (2 балла)" << endl;
    cout << "  c) Алгоритм Хакими (10 баллов)" << endl;
    cout << "  d) Задача Штейнера (12 баллов)" << endl;
    cout << "Введите букву (a/b/c/d): ";
    char choice;
    cin >> choice;

    switch (choice) {
        case 'a':
        case 'A': {
            string fname;
            cout << "Введите имя файла с данными (по умолчанию input_a.txt): ";
            cin >> fname;
            if (fname.empty()) fname = "input_a.txt";
            algorithmA(fname);
            break;
        }
        case 'b':
        case 'B': {
            string matFile, vecFile;
            cout << "Введите имя файла с матрицей расстояний (по умолчанию input_b_mat.txt): ";
            cin >> matFile;
            if (matFile.empty()) matFile = "input_b_mat.txt";
            cout << "Введите имя файла с вектором нагрузок (по умолчанию input_b_vec.txt): ";
            cin >> vecFile;
            if (vecFile.empty()) vecFile = "input_b_vec.txt";
            algorithmB(matFile, vecFile);
            break;
        }
        case 'c':
        case 'C': {
            string fname;
            cout << "Введите имя файла с матрицей смежности (по умолчанию input_c.txt): ";
            cin >> fname;
            if (fname.empty()) fname = "input_c.txt";
            algorithmC(fname);
            break;
        }
        case 'd':
        case 'D': {
            string fname;
            cout << "Введите имя файла с координатами вершин (по умолчанию input_d.txt): ";
            cin >> fname;
            if (fname.empty()) fname = "input_d.txt";
            algorithmD(fname);
            break;
        }
        default:
            cout << "Неверный выбор." << endl;
    }
    return 0;
}