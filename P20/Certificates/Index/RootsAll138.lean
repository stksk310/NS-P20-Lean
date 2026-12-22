import P20.Certificates.Roots.R_0_0
import P20.Certificates.Roots.R_0_1
import P20.Certificates.Roots.R_0_2
import P20.Certificates.Roots.R_0_3
import P20.Certificates.Roots.R_0_4
import P20.Certificates.Roots.R_0_5
import P20.Certificates.Roots.R_0_6
import P20.Certificates.Roots.R_0_7
import P20.Certificates.Roots.R_0_8
import P20.Certificates.Roots.R_0_9
import P20.Certificates.Roots.R_0_10
import P20.Certificates.Roots.R_0_11
import P20.Certificates.Roots.R_0_12
import P20.Certificates.Roots.R_0_13
import P20.Certificates.Roots.R_0_14
import P20.Certificates.Roots.R_0_15
import P20.Certificates.Roots.R_2_0
import P20.Certificates.Roots.R_2_1
import P20.Certificates.Roots.R_2_2
import P20.Certificates.Roots.R_2_3
import P20.Certificates.Roots.R_2_4
import P20.Certificates.Roots.R_2_5
import P20.Certificates.Roots.R_2_6
import P20.Certificates.Roots.R_2_7
import P20.Certificates.Roots.R_2_8
import P20.Certificates.Roots.R_2_9
import P20.Certificates.Roots.R_2_10
import P20.Certificates.Roots.R_2_11
import P20.Certificates.Roots.R_2_12
import P20.Certificates.Roots.R_2_13
import P20.Certificates.Roots.R_2_14
import P20.Certificates.Roots.R_2_15
import P20.Certificates.Roots.R_3_0
import P20.Certificates.Roots.R_3_1
import P20.Certificates.Roots.R_3_2
import P20.Certificates.Roots.R_3_3
import P20.Certificates.Roots.R_3_4
import P20.Certificates.Roots.R_3_5
import P20.Certificates.Roots.R_3_6
import P20.Certificates.Roots.R_3_7
import P20.Certificates.Roots.R_3_8
import P20.Certificates.Roots.R_3_9
import P20.Certificates.Roots.R_3_10
import P20.Certificates.Roots.R_3_11
import P20.Certificates.Roots.R_3_12
import P20.Certificates.Roots.R_4_0
import P20.Certificates.Roots.R_4_1
import P20.Certificates.Roots.R_4_2
import P20.Certificates.Roots.R_4_3
import P20.Certificates.Roots.R_4_4
import P20.Certificates.Roots.R_4_5
import P20.Certificates.Roots.R_4_6
import P20.Certificates.Roots.R_4_7
import P20.Certificates.Roots.R_4_8
import P20.Certificates.Roots.R_4_9
import P20.Certificates.Roots.R_4_10
import P20.Certificates.Roots.R_4_11
import P20.Certificates.Roots.R_4_12

namespace P20.E138

/-- the coverage check holds for every root -/
theorem allRoots : AllRootsOK allG survO := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · intro ms hms
    have e : markSets 0 = [[1], [2], [3], [4], [6], [8], [9], [1, 8], [1, 9], [2, 6], [2, 8], [2, 9], [3, 6], [3, 9], [4, 6], [4, 8]] := by decide
    rw [e] at hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact R_0_0 
    · exact R_0_1 
    · exact R_0_2 
    · exact R_0_3 
    · exact R_0_4 
    · exact R_0_5 
    · exact R_0_6 
    · exact R_0_7 
    · exact R_0_8 
    · exact R_0_9 
    · exact R_0_10 
    · exact R_0_11 
    · exact R_0_12 
    · exact R_0_13 
    · exact R_0_14 
    · exact R_0_15
  · intro ms hms
    have e : markSets 2 = [[1], [3], [4], [5], [6], [8], [9], [1, 5], [1, 8], [1, 9], [3, 5], [3, 6], [3, 9], [4, 5], [4, 6], [4, 8]] := by decide
    rw [e] at hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact R_2_0 
    · exact R_2_1 
    · exact R_2_2 
    · exact R_2_3 
    · exact R_2_4 
    · exact R_2_5 
    · exact R_2_6 
    · exact R_2_7 
    · exact R_2_8 
    · exact R_2_9 
    · exact R_2_10 
    · exact R_2_11 
    · exact R_2_12 
    · exact R_2_13 
    · exact R_2_14 
    · exact R_2_15
  · intro ms hms
    have e : markSets 3 = [[1], [2], [4], [5], [6], [9], [1, 5], [1, 9], [2, 5], [2, 6], [2, 9], [4, 5], [4, 6]] := by decide
    rw [e] at hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact R_3_0 
    · exact R_3_1 
    · exact R_3_2 
    · exact R_3_3 
    · exact R_3_4 
    · exact R_3_5 
    · exact R_3_6 
    · exact R_3_7 
    · exact R_3_8 
    · exact R_3_9 
    · exact R_3_10 
    · exact R_3_11 
    · exact R_3_12
  · intro ms hms
    have e : markSets 4 = [[1], [2], [3], [5], [6], [8], [1, 5], [1, 8], [2, 5], [2, 6], [2, 8], [3, 5], [3, 6]] := by decide
    rw [e] at hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact R_4_0 
    · exact R_4_1 
    · exact R_4_2 
    · exact R_4_3 
    · exact R_4_4 
    · exact R_4_5 
    · exact R_4_6 
    · exact R_4_7 
    · exact R_4_8 
    · exact R_4_9 
    · exact R_4_10 
    · exact R_4_11 
    · exact R_4_12

end P20.E138
