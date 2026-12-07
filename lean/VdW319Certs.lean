import VdW319Kernels

set_option maxRecDepth 32768

namespace VdW319Certs
open VdW319Kernels

def rupProof_W_3_3_9 : List (Clause × List Nat) := [
  ([(5, false), (7, false), (8, false)], [25, 27, 4, 7, 19, 2, 22]),
  ([(7, false), (8, false)], [0, 32, 13, 20, 3, 23, 1, 24]),
  ([(6, true), (8, false)], [0, 16, 27, 10, 21, 2, 4, 23]),
  ([(5, false), (8, false)], [0, 1, 28, 31, 4, 9, 10, 21]),
  ([(8, false)], [0, 1, 2, 15, 22, 33, 5, 10, 24]),
  ([(4, true), (5, true)], [0, 8, 14, 15, 17, 21, 11, 23]),
  ([(4, false), (2, false)], [1, 23, 29, 8, 30]),
  ([(5, true)], [1, 0, 2, 16]),
  ([(4, false)], [0, 1, 3, 34, 12, 30, 23, 36]),
  ([(0, true)], [0, 1, 4, 10, 12]),
  ([(6, true)], [0, 1, 2, 5, 18, 23]),
  ([(3, false)], [0, 1, 2, 3, 6, 29]),
  ([(7, false)], [0, 1, 2, 3, 4, 7, 19, 28, 42]),
  ([(2, true)], [0, 1, 2, 3, 4, 5, 8, 17, 20]),
  ([(1, true)], [0, 1, 2, 3, 4, 5, 6, 9, 20]),
  ([], [0, 1, 2, 3, 4, 5, 6, 7, 10, 31])
]
theorem vdw_3_3_upper_9_verified : ∀ σ : Nat → Bool, evalCNF σ (vdwCNF 3 9) = false := by
  intro σ
  cases hc : evalCNF σ (vdwCNF 3 9) with
  | false => rfl
  | true => exact False.elim (checkRupProof_unsat_sound rupProof_W_3_3_9 (vdwCNF 3 9) σ hc rfl)

def rupProof_W_3_4_18 : List (Clause × List Nat) := [
  ([(12, false), (13, false), (15, false), (16, false), (17, false)], [113, 114, 54, 94, 34, 98, 23, 30, 74, 1, 4, 6, 86]),
  ([(13, false), (15, false), (16, false), (17, false)], [0, 114, 61, 105, 21, 27, 49, 99, 37, 39, 75, 7, 84, 11, 86]),
  ([(9, false), (12, false), (14, true), (15, false), (16, false)], [103, 47, 110, 14, 56, 67, 0, 96, 19, 32, 78, 4, 8, 80]),
  ([(15, false), (16, false), (17, false)], [1, 119, 69, 0, 37, 42, 60, 97, 24, 30, 50, 55, 79, 80, 85]),
  ([(9, true), (12, false), (14, true), (15, true), (16, false)], [32, 38, 72, 98, 18, 25, 51, 56, 58, 76, 81]),
  ([(12, false), (14, true), (16, false), (17, false)], [1, 0, 73, 103, 45, 109, 11, 29, 41, 55, 79]),
  ([(14, true), (16, false), (17, false)], [0, 2, 64, 67, 72, 104, 110, 12, 26, 30, 42, 56, 78, 16, 20, 79]),
  ([(13, false), (12, true), (16, false), (17, false)], [0, 3, 65, 105, 47, 111, 27, 31, 43, 57, 81, 88, 17, 21, 90]),
  ([(12, true), (16, false), (17, false)], [0, 1, 4, 66, 71, 115, 22, 35, 41, 61, 85, 26, 28, 86]),
  ([(13, true), (16, false), (17, false)], [0, 2, 5, 73, 116, 23, 36, 90, 40, 51, 52, 86, 27, 87]),
  ([(16, false), (17, false)], [0, 1, 3, 6, 121, 50, 108, 38, 62, 66, 94, 29, 91, 10, 85, 20, 105]),
  ([(10, true), (13, false), (15, true), (17, false)], [0, 46, 51, 81, 109, 33, 39, 63, 67, 69, 86, 88, 93]),
  ([(9, true), (10, false), (15, true), (17, false)], [1, 34, 40, 70, 82, 97, 58, 98, 48, 54, 94, 22, 84, 96]),
  ([(6, true), (5, true), (9, false), (13, false), (16, true)], [43, 49, 59, 106, 17, 32, 53, 56, 58, 88, 103, 22, 42, 116]),
  ([(13, false), (15, true), (17, false)], [2, 1, 3, 84, 112, 0, 99, 32, 106, 15, 30, 88]),
  ([(15, true), (17, false)], [0, 4, 77, 2, 79, 83, 120, 22, 29, 42, 70, 87, 33, 89, 32, 57, 93]),
  ([(12, true), (9, false), (13, true), (16, true)], [71, 78, 79, 82, 113, 118, 29, 36, 40, 52, 67, 0, 88, 93, 101]),
  ([(9, false), (13, true), (17, false)], [1, 6, 0, 79, 118, 63, 122, 24, 44, 48, 59, 93, 35, 89, 103]),
  ([(13, true), (17, false)], [0, 2, 7, 40, 57, 75, 80, 94, 25, 102]),
  ([(9, true), (10, false), (17, false)], [0, 3, 8, 41, 132, 65, 67, 104, 53, 73, 86, 92, 98, 30, 101, 102]),
  ([(10, false), (17, false)], [0, 1, 4, 9, 118, 6, 121, 75, 87, 105, 40, 112, 21, 36, 94]),
  ([(17, false)], [0, 2, 5, 10, 56, 134, 67, 77, 81, 110, 47, 107, 29, 101, 25, 39, 96]),
  ([(11, true), (10, true), (16, true)], [0, 51, 57, 63, 68, 78, 82, 84, 87, 93, 96, 29, 102, 22, 104]),
  ([(10, true), (16, true)], [0, 1, 52, 58, 85, 94, 113, 74, 132, 38, 45, 60, 70, 95, 29, 100]),
  ([(12, true), (9, true), (16, true)], [0, 2, 39, 46, 68, 75, 79, 82, 83, 91, 103, 109]),
  ([(9, true), (16, true)], [0, 1, 3, 40, 47, 84, 96, 135, 66, 71, 73, 90, 101, 32, 103, 104, 110]),
  ([(11, true), (16, true)], [0, 2, 4, 67, 72, 91, 97, 102, 33, 111, 26, 27, 105, 46, 52, 106, 113]),
  ([(16, true)], [0, 1, 3, 5, 98, 132, 34, 82, 103, 45, 128, 13, 54, 57, 63, 99, 117]),
  ([(11, false), (9, false), (10, false)], [0, 6, 133, 136, 61, 79, 107, 42, 118, 36, 37, 55, 104, 30, 113, 119]),
  ([(11, true), (10, false)], [1, 7, 70, 94, 140, 80, 92, 122, 62, 124, 34, 41, 46, 73, 101, 105, 109]),
  ([(11, false), (10, false)], [1, 2, 8, 45, 89, 111, 55, 74, 134, 66, 72, 114, 47, 105, 36, 124]),
  ([(10, false)], [0, 1]),
  ([(3, true)], [0, 4, 10, 61]),
  ([(9, true)], [0, 1, 5, 11, 48, 85, 89, 92, 114, 52, 77, 78, 105, 37, 110, 65, 111]),
  ([(12, false), (11, false)], [0, 1, 2, 6, 12, 123, 53, 77, 79, 118, 38, 64, 70, 74, 106, 109]),
  ([(7, false), (11, false)], [0, 1, 2, 3, 7, 13, 88, 96, 123, 39, 75, 109, 54, 65, 107, 125]),
  ([(11, false)], [0, 1, 2, 3, 4, 8, 14, 56, 68, 85, 87]),
  ([(5, true)], [0, 3, 4, 5, 9, 15, 41, 75, 77, 78]),
  ([(14, true)], [0, 1, 4, 5, 6, 10, 16, 83, 92, 98, 35, 88, 102, 103]),
  ([(12, true)], [0, 1, 2, 5, 6, 7, 11, 17, 90, 92, 99]),
  ([(7, false)], [0, 1, 2, 3, 6, 7, 8, 12, 18, 118, 52, 114, 40, 122, 43, 128]),
  ([(6, false)], [0, 1, 2, 3, 4, 7, 8, 9, 13, 19, 73, 90, 91, 115, 121, 41, 123]),
  ([(4, true)], [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 20, 52, 59, 73, 74]),
  ([(13, true)], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 21, 55, 62, 85, 92]),
  ([(15, true)], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 22, 56, 63, 86, 94]),
  ([(8, true)], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 23, 57, 64, 87]),
  ([(2, true)], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 18, 24, 58, 65]),
  ([(1, true)], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 19, 25, 59]),
  ([], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 20, 26, 120, 125])
]
theorem vdw_3_4_upper_18_verified : ∀ σ : Nat → Bool, evalCNF σ (vdwCNF 4 18) = false := by
  intro σ
  cases hc : evalCNF σ (vdwCNF 4 18) with
  | false => rfl
  | true => exact False.elim (checkRupProof_unsat_sound rupProof_W_3_4_18 (vdwCNF 4 18) σ hc rfl)

def rupProof_W_3_5_22 : List (Clause × List Nat) := [
  ([(10, true), (12, true), (15, false), (17, true), (19, false)], [35, 65, 69, 80, 81, 127]),
  ([(12, true), (15, false), (16, false), (17, true), (19, false)], [0, 66, 142, 78, 86, 91, 98, 128, 34, 137, 3, 60, 61, 115, 12, 30, 140]),
  ([(15, false), (16, false), (18, false), (19, false), (20, false), (21, false)], [159, 0, 149, 19, 79, 154, 44, 89, 121, 33, 59, 119, 8, 48, 56, 112, 115]),
  ([(7, false), (14, true), (15, true), (16, false), (17, true), (19, false), (21, false)], [90, 97, 103, 144, 38, 53, 60, 84, 86, 122, 19, 20, 115, 3, 123, 128]),
  ([(9, true), (12, false), (7, true), (14, true), (16, false), (20, false)], [10, 46, 51, 65, 66, 71, 82, 117]),
  ([(12, false), (7, true), (14, true), (13, false), (16, false), (17, true), (20, false)], [0, 11, 72, 92, 150, 40, 45, 62, 88, 117]),
  ([(7, true), (14, true), (20, false), (13, false), (16, false), (17, true)], [0, 12, 30, 71]),
  ([(14, true), (15, true), (16, false), (17, true), (19, false), (20, false), (21, false)], [3, 0, 13, 22, 70, 71, 72, 2, 101]),
  ([(16, false), (18, false), (19, false), (20, false), (21, false)], [5, 166, 0, 103, 161, 73, 84, 149, 43, 58, 77, 88, 124, 130, 8, 31, 132, 133]),
  ([(9, false), (10, false), (8, false), (13, false), (7, false), (15, false), (16, true)], [145, 67, 142, 47, 126, 20, 136, 61, 148]),
  ([(12, true), (13, false), (7, false), (14, false), (16, true), (17, true), (18, false), (19, false)], [81, 103, 111, 9, 0, 27, 36, 66, 127, 133]),
  ([(13, false), (7, false), (14, false), (16, true), (17, true), (18, false), (19, false), (21, false)], [0, 112, 158, 28, 37, 161, 62, 69, 85, 128, 134]),
  ([(7, false), (14, false), (16, true), (17, true), (18, false), (19, false), (21, false)], [0, 89, 94, 107, 159, 83, 97, 105, 139, 148, 14, 126, 23, 41, 151]),
  ([(14, false), (16, true), (17, true), (18, false), (19, false), (21, false)], [0, 78, 114, 160, 30, 39, 60, 74, 75, 90, 135]),
  ([(7, true), (2, false), (1, false), (9, true), (14, true)], [20, 56, 61, 75, 76, 81, 92, 124, 45, 48, 125]),
  ([(18, false), (19, false), (21, false), (20, false)], [6, 174, 1, 102, 106, 113, 162, 32, 41, 0, 57, 92, 132, 50, 72, 83, 125, 19, 130]),
  ([(13, false), (7, false), (12, false), (15, false), (16, false), (18, true), (19, false)], [157, 43, 99, 166, 60, 90, 168]),
  ([(7, false), (15, false), (17, true), (18, true), (19, false), (20, false)], [121, 15, 0, 89, 94, 114, 148, 61, 144, 37, 46, 52, 131, 19, 136, 139, 149]),
  ([(13, true), (9, false), (7, true), (12, false), (16, false), (18, true), (20, false)], [33, 81, 84, 90, 149, 62, 160]),
  ([(13, false), (7, true), (12, false), (15, false), (16, false), (17, true), (20, false)], [12, 169, 51, 70, 81, 145, 33, 73, 150, 40, 59, 63, 133, 162]),
  ([(15, false), (17, true), (18, true), (19, false), (20, false)], [2, 85, 124, 0, 1, 15, 28, 35, 67, 81, 82, 83, 97]),
  ([(7, true), (14, false), (15, true), (17, true), (18, true)], [85, 86, 116, 122, 123, 124, 169, 48, 56, 61, 71, 105, 136, 37, 38, 134, 141, 143]),
  ([(4, false), (5, false), (3, false), (2, false), (12, false), (15, true), (16, false), (20, false)], [137, 38, 135, 142, 36, 144, 28, 79, 116, 147, 30, 39, 100, 6, 101]),
  ([(17, true), (19, false), (20, false), (21, false)], [7, 2, 115, 118, 124, 15, 1, 164, 50, 58, 73, 0, 67, 145, 26, 39, 62, 91, 135]),
  ([(11, false), (14, false), (10, true), (15, true), (16, false), (17, false), (20, false), (21, false)], [74, 158, 40, 79, 92, 93, 142, 57, 87, 96, 8, 136, 27, 1, 140]),
  ([(10, true), (15, true), (16, false), (19, false), (20, false), (21, false)], [1, 9, 52, 75, 108, 0, 69, 89, 99, 105, 2, 111, 143, 39, 41, 136, 153]),
  ([(14, false), (10, false), (15, true), (16, false), (18, true), (19, false)], [118, 129, 169, 42, 98, 167, 4, 80, 87, 90, 144, 48, 56, 138, 29, 145]),
  ([(15, true), (16, false), (19, false), (20, false), (21, false)], [1, 3, 11, 0, 119, 121, 168, 22, 33, 91, 162, 57, 73, 139]),
  ([(14, true), (10, false), (13, true), (16, false), (18, true), (20, false)], [100, 118, 122, 159, 70, 9, 72, 164, 49, 66, 142, 30, 144, 153]),
  ([(10, false), (13, true), (16, false), (17, false), (18, true), (20, false)], [0, 101, 172, 88, 114, 121, 163, 78, 81, 82, 148, 40, 44, 156]),
  ([(16, false), (19, false), (20, false), (21, false)], [2, 6, 14, 185, 0, 57, 93, 102, 113, 174, 74, 104, 110, 143, 34, 158, 32, 44, 145]),
  ([(13, true), (16, true), (17, false), (18, true), (20, false)], [103, 113, 127, 130, 175, 75, 89, 106, 116, 117, 120, 152, 157, 41, 63, 159, 160]),
  ([(10, false), (15, true), (13, false), (16, true), (18, true)], [124, 130, 133, 135, 137, 180, 76, 90, 96, 120, 149, 48, 153, 32, 42, 58, 144]),
  ([(19, false), (20, false), (21, false)], [2, 9, 17, 1, 132, 188, 0, 60, 76, 83, 125, 168, 41, 67, 101, 107, 143, 144, 155]),
  ([(15, true), (16, true), (20, false), (21, false)], [0, 122, 130, 132, 135, 178, 41, 50, 105, 182, 77, 84, 89, 102, 146, 152]),
  ([(11, false), (14, false), (10, true), (15, false), (16, true), (19, true), (20, false)], [53, 78, 117, 185, 87, 104, 157, 58, 59, 61, 62, 151, 70, 72, 153]),
  ([(11, true), (10, true), (15, false), (16, true), (19, true)], [54, 72, 79, 94, 110, 116, 118, 125, 148, 40, 43, 45, 151, 63, 152, 42, 154, 162]),
  ([(10, true), (16, true), (20, false), (21, false)], [2, 3, 0, 1, 55, 80, 94, 115, 118, 119, 120, 163, 72, 155, 41, 67, 175]),
  ([(14, true), (15, false), (16, true), (19, true), (21, false)], [116, 129, 134, 137, 176, 95, 96, 178, 44, 84, 92, 152, 138, 156, 50, 173]),
  ([(12, false), (9, false), (14, false), (10, false), (15, false), (16, true), (19, true)], [135, 184, 75, 97, 128, 151, 46, 29, 165]),
  ([(9, false), (10, false), (15, false), (16, true), (19, true), (21, false)], [1, 0, 92, 111, 133, 136, 30, 64, 105, 154, 45, 158, 52, 160, 72, 161]),
  ([(12, true), (2, false), (9, true), (14, false), (10, false), (15, false), (19, true), (20, false)], [93, 97, 155, 49, 164]),
  ([(16, true), (20, false), (21, false)], [4, 7, 8, 1, 3, 68, 0, 138, 190, 78, 100, 104, 165, 50, 86, 146, 152, 55, 153, 156]),
  ([(12, false), (9, true), (14, false), (15, false), (16, false), (19, true), (20, false)], [195, 92, 109, 118, 120, 177, 76, 111, 13, 157, 46, 167, 192]),
  ([(13, true), (9, true), (14, false), (15, false), (16, false), (20, false)], [93, 119, 121, 178, 77, 105, 112, 14, 158, 47, 168, 49, 0, 10, 171]),
  ([(9, true), (14, false), (15, false), (20, false), (21, false)], [2, 0, 11, 1, 97, 101, 199, 62, 110, 151, 164, 81, 119, 3, 159, 46, 162]),
  ([(13, false), (9, false), (14, false), (15, false), (16, false), (19, true), (20, false)], [198, 98, 200, 111, 152, 153, 179, 82, 126, 160, 51, 162, 46, 166, 49, 169]),
  ([(11, true), (13, true), (14, false), (16, false), (20, false)], [122, 132, 133, 200, 28, 91, 119, 160, 178]),
  ([(18, true), (11, false), (13, true), (14, false), (19, true), (20, false)], [114, 120, 144, 154, 18, 66, 75, 170, 52, 97, 98, 100, 101, 161, 77, 86, 160]),
  ([(9, false), (14, false), (20, false), (15, false), (16, false), (19, true)], [2, 1, 0, 115, 202, 101, 174, 82, 86, 171, 59, 69, 168, 51, 72, 163]),
  ([(14, false), (15, false), (20, false), (21, false)], [4, 7, 0, 16]),
  ([(13, true), (15, false), (20, false), (21, false)], [0, 8, 17, 117, 129, 141, 198, 22, 69, 78, 108, 123, 134]),
  ([(12, false), (15, false), (20, false), (21, false)], [0, 1, 9, 18, 130, 199, 135, 158, 187, 197, 88, 96, 100, 165, 58, 169, 52, 66, 173]),
  ([(15, false), (20, false), (21, false)], [0, 1, 2, 10, 19, 105, 131, 134, 167, 58, 59, 183, 54, 56, 185]),
  ([(14, true), (20, false), (21, false)], [0, 11, 20, 132, 142, 148, 156, 189, 104, 106, 196, 70, 76, 173, 92, 100, 171]),
  ([(20, false), (21, false)], [0, 1, 12, 21, 143, 157, 30, 199, 71, 174, 94, 109, 172, 6, 88, 204, 60, 107, 111, 165, 171]),
  ([(13, true), (19, true), (9, false), (15, true), (21, false)], [0, 116, 122, 140, 142, 150, 151, 152, 164, 175, 72, 179, 56, 66, 168, 101, 108, 180]),
  ([(19, true), (9, false), (14, false), (15, true), (21, false)], [0, 1, 141, 145, 159, 165, 192, 109, 199, 73, 79, 180, 95, 103, 174]),
  ([(12, true), (13, false), (9, false), (14, false), (15, true), (21, false)], [0, 2, 103, 142, 150, 151, 188, 82, 122, 123, 181, 63, 104, 112, 176, 180]),
  ([(13, false), (9, false), (14, false), (15, true), (21, false)], [0, 1, 3, 143, 204, 87, 123, 200, 26, 45, 117, 182]),
  ([(12, false), (13, true), (9, false), (15, true), (21, false)], [3, 4, 120, 144, 146, 154, 155, 197, 76, 93, 132, 172, 63, 67, 179]),
  ([(9, false), (14, false), (15, true), (21, false)], [1, 0, 3, 5, 106, 121, 145, 146, 153, 154, 156, 180, 76, 77, 182, 61, 71, 185, 197]),
  ([(13, true), (14, false), (15, true), (21, false)], [0, 6, 96, 111, 122, 137, 138, 139, 146, 196, 78, 123, 134, 181, 69, 88, 158, 172, 185]),
  ([(14, false), (15, true), (21, false)], [0, 1, 7, 97, 139, 147, 211, 91, 125, 151, 204, 30, 49, 121, 186]),
  ([(9, true), (8, false), (14, true), (10, false), (15, true)], [98, 106, 140, 142, 143, 8, 158, 162, 164, 177, 70, 72, 181, 64, 77, 184, 78, 194]),
  ([(11, true), (16, false), (13, false), (10, false), (15, true)], [129, 153, 195, 109, 206]),
  ([(15, true), (21, false)], [2, 10, 139, 150, 1, 160, 164, 0, 166, 201, 205, 72, 96, 112, 178, 90, 111, 118, 158, 176, 177]),
  ([(17, false), (13, false), (9, false), (21, false)], [0, 11, 202, 213, 95, 115, 222, 103, 119, 175, 193, 81, 105, 113, 125, 177, 71, 184]),
  ([(12, false), (13, false), (9, false), (21, false)], [0, 1, 12, 168, 215, 172, 174, 51, 218, 96, 100, 112, 119, 183, 82, 180, 77, 188]),
  ([(13, false), (9, false), (21, false)], [0, 1, 2, 13, 114, 134, 162, 67, 121, 169, 175, 199, 78, 87, 104, 138, 149, 179, 92, 185]),
  ([(19, true), (7, false), (1, true), (11, false), (14, false), (12, true), (6, false), (9, false), (20, true)], [88, 115, 122, 163, 178, 179, 0, 3, 193, 70, 80, 194]),
  ([(12, true), (9, false), (21, false)], [1, 4, 15, 116, 131, 156, 161, 164, 190, 86, 0, 69, 198, 81, 82, 104, 182, 80, 192]),
  ([(7, false), (8, false), (16, false), (3, true), (12, false), (6, false), (9, false), (20, true)], [204, 83, 101, 185, 76, 189, 125, 5, 191, 100, 108, 123, 193]),
  ([(9, false), (21, false)], [1, 3, 6, 17, 133, 199, 106, 211, 178, 0, 88, 103, 105, 136, 139, 192]),
  ([(18, true), (16, false), (12, false), (13, true), (9, true)], [82, 123, 146, 149, 151, 187, 116, 196, 94, 95, 101, 44, 182, 47, 201, 86, 193, 208]),
  ([(16, false), (12, false), (13, true), (21, false)], [1, 0, 8, 19, 124, 135, 150, 152, 194, 90, 231, 117, 148, 153, 188, 75, 84, 195, 196]),
  ([(16, true), (13, true), (21, false)], [2, 9, 20, 102, 125, 136, 151, 153, 158, 169, 172, 181, 199, 118, 149, 187, 82, 196, 197]),
  ([(13, true), (21, false)], [0, 1, 3, 10, 21, 122, 126, 133, 152, 154, 167, 196, 92, 201, 87, 110, 188, 85, 86, 198]),
  ([(8, true), (12, true), (21, false)], [0, 4, 11, 22, 119, 134, 139, 146, 149, 151, 195, 91, 95, 202, 88, 201, 86, 186, 208]),
  ([(7, false), (12, true), (21, false)], [0, 1, 5, 12, 23, 124, 135, 172, 207, 92, 131, 77, 196, 83, 153, 160, 190, 106, 198]),
  ([(12, true), (21, false)], [0, 1, 2, 6, 13, 24, 104, 125, 127, 136, 142, 145, 173, 191, 86, 88, 89, 199, 200, 201]),
  ([(14, true), (21, false)], [0, 3, 7, 14, 25, 123, 154, 159, 181, 232, 109, 143, 155, 198, 94, 95, 192, 89, 201, 202]),
  ([(21, false)], [0, 1, 4, 8, 15, 26, 232, 110, 144, 156, 234, 140, 187, 205]),
  ([(11, false), (12, false), (13, false), (9, true)], [0, 162, 233, 125, 150, 161, 210, 114, 234, 100, 118, 183, 62, 200]),
  ([(12, false), (13, false), (9, true)], [0, 1, 103, 146, 158, 163, 173, 201, 126, 128, 225, 40, 112, 120, 191, 193]),
  ([(14, true), (16, false), (13, false), (9, true)], [0, 2, 122, 127, 141, 152, 161, 163, 83, 166, 202, 98, 104, 205, 85, 110, 199, 209]),
  ([(16, false), (13, false), (9, true)], [0, 1, 3, 123, 142, 162, 240, 84, 103, 138, 151, 192, 193]),
  ([(13, false), (9, true)], [0, 2, 4, 113, 124, 143, 158, 163, 176, 178, 180, 209, 100, 134, 139, 214]),
  ([(12, true), (9, true)], [0, 5, 125, 137, 144, 163, 164, 165, 178, 222, 129, 149, 156, 159, 43, 160, 197, 208, 212]),
  ([(16, false), (9, true)], [0, 1, 6, 14, 138, 164, 166, 168, 245, 131, 156, 167, 216, 120, 122, 202, 217]),
  ([(14, true), (9, true)], [0, 1, 2, 7, 116, 132, 139, 157, 165, 167, 168, 169, 172, 189, 217, 121, 123, 201, 211]),
  ([(9, true)], [0, 1, 2, 3, 8, 117, 140, 166, 168, 170, 173, 187, 213, 98, 124, 152, 163, 205, 151, 211, 214]),
  ([(11, false), (19, false), (15, false), (14, false), (13, true)], [0, 9, 145, 189, 226, 125, 164, 217, 107, 146, 155, 215, 116, 204, 93, 99, 218]),
  ([(11, true), (15, false), (14, false), (13, true)], [1, 10, 112, 146, 178, 182, 45, 121, 153, 190, 202, 219, 125, 20, 126]),
  ([(11, false), (15, false), (13, true), (14, false)], [1, 2, 11, 147, 160, 190, 44, 154, 191, 202, 203]),
  ([(15, false), (14, false), (13, true)], [0, 1]),
  ([(14, false), (13, true)], [0, 4, 13, 149, 182, 191, 199, 230, 112, 129, 212, 150, 159, 162, 219, 120, 208, 97, 103, 245]),
  ([(11, false), (13, true)], [0, 5, 14, 150, 164, 187, 191, 194, 222, 130, 229, 99, 154, 157, 211]),
  ([(13, true)], [0, 1, 6, 15, 117, 151, 165, 168, 183, 184, 185, 187, 214, 134, 230, 100, 155, 158, 68, 211, 118, 212]),
  ([(3, true), (5, true), (8, false), (11, true), (7, false)], [0, 7, 16, 110, 128, 135, 136, 150, 188, 212, 101, 26, 103, 33, 82, 216]),
  ([(10, true), (12, false), (11, true), (14, true)], [1, 8, 17, 119, 157, 167, 170, 183, 187, 189, 218, 0, 104, 150, 212]),
  ([(10, false), (5, true), (8, false), (1, false), (7, false)], [2, 9, 18, 218, 130, 139, 237]),
  ([(11, true), (14, true)], [3, 10, 19, 121, 169, 172, 189, 191, 220, 0, 1, 2, 106, 152, 154, 159, 182]),
  ([(14, true)], [0, 4, 11, 20, 170, 236, 243, 153, 201, 206, 233, 132, 141, 239, 106, 119, 125, 144, 176, 215]),
  ([(8, true), (10, false), (12, true), (5, true)], [0, 5, 12, 21, 126, 141, 145, 152, 156, 175, 234, 150, 169, 227, 77, 250]),
  ([(10, false), (12, true), (5, true), (11, false)], [0, 1, 6, 13, 22, 142, 157, 244, 129, 151, 170, 226, 117, 150, 228, 197, 249]),
  ([(12, true), (5, true), (11, false)], [0, 2, 7, 14, 23, 110, 143, 156, 158, 105, 175, 233, 130, 146, 152, 216, 217]),
  ([(5, true), (11, false)], [0, 3, 8, 15, 24, 252, 111, 157, 247, 137, 147, 153, 219]),
  ([(12, false), (11, false)], [0, 4, 9, 16, 25, 241, 253, 148, 258, 192, 211, 261, 209, 226, 124, 126, 230, 108, 118, 131, 220]),
  ([(5, false), (11, false)], [0, 5, 10, 17, 26, 146, 234, 133, 174, 227, 121, 229, 114, 163, 168, 231]),
  ([(11, false)], [0, 1, 2]),
  ([(1, true)], [0, 7, 12, 19, 28, 125, 130]),
  ([(16, true)], [0, 1, 8, 13, 20, 29, 170, 201]),
  ([(12, true), (5, false)], [0, 1, 2, 9, 14, 21, 30, 150, 193, 47, 229, 137, 178, 228, 154, 157, 158, 63, 227, 118, 231]),
  ([(12, false)], [1, 2, 3, 10, 15, 22, 31, 266, 48, 164, 178, 198, 202, 217, 230, 149, 232]),
  ([(3, true)], [0, 1, 2, 3, 4, 11, 16, 23, 32, 144, 145, 15, 10, 119, 137, 150, 151, 152]),
  ([(10, true)], [0, 1, 2, 3, 4, 5, 12, 17, 24, 33, 120, 164, 166, 167, 168, 196]),
  ([(5, false)], [0, 1, 2, 3]),
  ([(15, true)], [0, 1, 2, 3, 5, 6, 7, 13, 14, 16, 19, 26, 35, 52]),
  ([(8, true)], [0, 1, 2, 3, 4, 6, 7, 8, 14]),
  ([(17, true)], [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 18, 21, 28, 37, 118, 70, 144, 165, 166, 171]),
  ([(19, true)], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 17, 19, 22, 29, 38, 71, 145, 166, 167, 173]),
  ([(18, false)], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 18, 20, 23, 30, 39, 146, 168, 243, 167, 245]),
  ([], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 19, 21, 24, 31, 40, 147, 167, 169, 233, 244])
]
theorem vdw_3_5_upper_22_verified : ∀ σ : Nat → Bool, evalCNF σ (vdwCNF 5 22) = false := by
  intro σ
  cases hc : evalCNF σ (vdwCNF 5 22) with
  | false => rfl
  | true => exact False.elim (checkRupProof_unsat_sound rupProof_W_3_5_22 (vdwCNF 5 22) σ hc rfl)

def witness_W3_3_8 : List Bool := [false, false, true, true, false, false, true, true]
theorem vdw_3_3_lower_8_verified : checkVdWLower 3 8 witness_W3_3_8 = true := rfl

def witness_W3_4_17 : List Bool := [true, true, true, false, false, true, false, true, true, true, false, false, true, false, true, true, true]
theorem vdw_3_4_lower_17_verified : checkVdWLower 4 17 witness_W3_4_17 = true := rfl

def witness_W3_5_21 : List Bool := [true, false, true, false, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, true, true]
theorem vdw_3_5_lower_21_verified : checkVdWLower 5 21 witness_W3_5_21 = true := rfl

def witness_W3_6_31 : List Bool := [false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, false, false, true, true, true, true, true, false, false, true, true, true, true, true]
theorem vdw_3_6_lower_31_verified : checkVdWLower 6 31 witness_W3_6_31 = true := rfl

def witness_W3_7_45 : List Bool := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, false, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true, true]
theorem vdw_3_7_lower_45_verified : checkVdWLower 7 45 witness_W3_7_45 = true := rfl

def witness_W3_8_57 : List Bool := [true, false, true, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, true, false, true, true, true, true]
theorem vdw_3_8_lower_57_verified : checkVdWLower 8 57 witness_W3_8_57 = true := rfl

def witness_W3_9_76 : List Bool := [true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true]
theorem vdw_3_9_lower_76_verified : checkVdWLower 9 76 witness_W3_9_76 = true := rfl

def witness_W3_10_96 : List Bool := [true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true]
theorem vdw_3_10_lower_96_verified : checkVdWLower 10 96 witness_W3_10_96 = true := rfl

def witness_W3_11_113 : List Bool := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false]
theorem vdw_3_11_lower_113_verified : checkVdWLower 11 113 witness_W3_11_113 = true := rfl

def witness_W3_12_134 : List Bool := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true]
theorem vdw_3_12_lower_134_verified : checkVdWLower 12 134 witness_W3_12_134 = true := rfl

end VdW319Certs
