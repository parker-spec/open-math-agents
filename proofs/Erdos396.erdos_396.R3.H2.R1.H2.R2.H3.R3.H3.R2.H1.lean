import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H1 := by
  intro k t p hp _ hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) (k + 1)) t
