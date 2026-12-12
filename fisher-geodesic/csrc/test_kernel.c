/* SPDX-License-Identifier: MIT
 * Standalone sanitizer exercise. No Python runtime or dynamic loading.
 */
#include "geodesic_relax.h"
#include "cloud_cat0.h"
#include "ksy_packets.h"
#include <math.h>
#include <stdint.h>

int main(void) {
    double W[] = {1, 0, 0, 1, 0, 0}, b[] = {0, 0, 0};
    Fisher f = {2, 3, W, b, 0.01};
    double loop[] = {0, 0, 0.1, 0, 0.1, 0.1, 0, 0.1, 0, 0};
    double v[] = {0.01, 0};
    if (ladder(&f, 4, loop, v) || !(v[1] > 1e-6 && v[1] < 1e-5)) return 1;
    double path[] = {-0.6, -1, 0, 0, 0.8, 0.9};
    if (relax(&f, 2, path, 6) || !isfinite(path[2]) || path[2] == 0) return 2;
    if (!relax(&f, SIZE_MAX, path, 6) || !ladder(&f, 0, loop, v)) return 3;
    double G[2*MAX_DIM*MAX_DIM] = {0}, grad[MAX_DIM] = {0}, u[MAX_DIM];
    if (!direction(2, MAX_DIM, G, grad, u)) return 4;
    for (size_t i = 0; i < MAX_DIM; ++i) {
        G[i*MAX_DIM+i] = 1;
        G[(i+MAX_DIM)*MAX_DIM+i] = 1;
        grad[i] = i;
    }
    if (direction(2, MAX_DIM, G, grad, u)) return 5;
    for (size_t i = 0; i < MAX_DIM; ++i)
        if (!(fabs(u[i] + grad[i]/2) < 1e-12)) return 6;
    double a[] = {1, 0, 0, 1}, c[] = {5, 4, 4, 5}, t = 0.5, result[4];
    if (cloud_geodesic(1, 2, a, c, &t, result) ||
        fabs(result[0]-2) > 1e-13 || fabs(result[1]-1) > 1e-13) return 7;
    if (cloud_metrics(1, 2, a, c, &t, result) ||
        fabs(result[0] - (log(3)-t)/2) > 1e-13 ||
        fabs(result[1] - log(3)) > 1e-13 || fabs(result[2] - log(3)) > 1e-13) return 8;
    if (!cloud_geodesic(SIZE_MAX, 2, a, c, &t, result) ||
        !cloud_metrics(1, CLOUD_MAX_DIM+1, a, c, &t, result)) return 9;
    double pair[] = {2.125, 1.875, 1.875, 2.125}, envelopes[8];
    if (cloud_join_meet(1, 2, a, pair, envelopes) ||
        fabs(envelopes[0]-2.5) > 1e-13 || fabs(envelopes[1]-1.5) > 1e-13 ||
        fabs(envelopes[4]-0.625) > 1e-13 || fabs(envelopes[5]-0.375) > 1e-13 ||
        !cloud_join_meet(SIZE_MAX, 2, a, pair, envelopes)) return 10;
    double nodes[] = {-1, 0, 1}, packets[] = {0, -1, 1, 10, 20, 30, 2, 3, 1}, coef[3];
    if (ksy_consensus(3, 2, 1, nodes, packets, coef) ||
        fabs(coef[1]-1) > 1e-12 || fabs(coef[2]-1) > 1e-12 ||
        !ksy_consensus(SIZE_MAX, 2, 1, nodes, packets, coef)) return 30;
    return 0;
}
