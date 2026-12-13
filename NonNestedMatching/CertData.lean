/-
Copyright 2026 Lucas Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import NonNestedMatching.CertEngine

/-!
# Kernel-verified finite Ramsey decision-tree certificates (`n = 2, 3, 4, 5`)

Contains explicit `CertTree` witnesses verified in the Lean kernel by `decide` (zero
`native_decide`, chunked to at most three nested `branch` constructors per declaration, with
`leaf` nodes permitted below those branches so full tree depths remain unchanged) for `(5, 2)`,
`(8, 3)`, `(11, 4)`, and `(14, 5)`.
-/

@[expose] public section

namespace Arxiv.«2511.02892»

abbrev x5_0 : Fin 5 := ⟨0, by decide⟩
abbrev x5_1 : Fin 5 := ⟨1, by decide⟩
abbrev x5_2 : Fin 5 := ⟨2, by decide⟩
abbrev x5_3 : Fin 5 := ⟨3, by decide⟩
abbrev x5_4 : Fin 5 := ⟨4, by decide⟩

abbrev x8_0 : Fin 8 := ⟨0, by decide⟩
abbrev x8_1 : Fin 8 := ⟨1, by decide⟩
abbrev x8_2 : Fin 8 := ⟨2, by decide⟩
abbrev x8_3 : Fin 8 := ⟨3, by decide⟩
abbrev x8_4 : Fin 8 := ⟨4, by decide⟩
abbrev x8_5 : Fin 8 := ⟨5, by decide⟩
abbrev x8_6 : Fin 8 := ⟨6, by decide⟩
abbrev x8_7 : Fin 8 := ⟨7, by decide⟩

abbrev x11_0 : Fin 11 := ⟨0, by decide⟩
abbrev x11_1 : Fin 11 := ⟨1, by decide⟩
abbrev x11_2 : Fin 11 := ⟨2, by decide⟩
abbrev x11_3 : Fin 11 := ⟨3, by decide⟩
abbrev x11_4 : Fin 11 := ⟨4, by decide⟩
abbrev x11_5 : Fin 11 := ⟨5, by decide⟩
abbrev x11_6 : Fin 11 := ⟨6, by decide⟩
abbrev x11_7 : Fin 11 := ⟨7, by decide⟩
abbrev x11_8 : Fin 11 := ⟨8, by decide⟩
abbrev x11_9 : Fin 11 := ⟨9, by decide⟩
abbrev x11_10 : Fin 11 := ⟨10, by decide⟩

abbrev x14_0 : Fin 14 := ⟨0, by decide⟩
abbrev x14_1 : Fin 14 := ⟨1, by decide⟩
abbrev x14_2 : Fin 14 := ⟨2, by decide⟩
abbrev x14_3 : Fin 14 := ⟨3, by decide⟩
abbrev x14_4 : Fin 14 := ⟨4, by decide⟩
abbrev x14_5 : Fin 14 := ⟨5, by decide⟩
abbrev x14_6 : Fin 14 := ⟨6, by decide⟩
abbrev x14_7 : Fin 14 := ⟨7, by decide⟩
abbrev x14_8 : Fin 14 := ⟨8, by decide⟩
abbrev x14_9 : Fin 14 := ⟨9, by decide⟩
abbrev x14_10 : Fin 14 := ⟨10, by decide⟩
abbrev x14_11 : Fin 14 := ⟨11, by decide⟩
abbrev x14_12 : Fin 14 := ⟨12, by decide⟩
abbrev x14_13 : Fin 14 := ⟨13, by decide⟩

def fixedF_5_2 : List (Fin 5 × Fin 5) :=
  [(x5_0, x5_2)]

def fixedT_5_2 : List (Fin 5 × Fin 5) :=
  []

def tree_5_2_c7 : CertTree 5 :=
  .branch x5_1 x5_4
    (.leaf false [(x5_0, x5_2), (x5_1, x5_4)])
    (.branch x5_0 x5_3
       (.branch x5_2 x5_4
          (.leaf false [(x5_0, x5_3), (x5_2, x5_4)])
          (.leaf true [(x5_1, x5_3), (x5_2, x5_4)]))
       (.leaf true [(x5_0, x5_3), (x5_1, x5_4)]))

def tree_5_2 : CertTree 5 :=
  .branch x5_1 x5_3
    (.leaf false [(x5_0, x5_2), (x5_1, x5_3)])
    tree_5_2_c7

theorem tree_5_2_ok :
    verifyCertTree 2 2 tree_5_2 fixedF_5_2 fixedT_5_2 = true := by
  decide

def fixedF_8_3_opp : List (Fin 8 × Fin 8) :=
  [(x8_0, x8_1), (x8_0, x8_2), (x8_0, x8_3), (x8_1, x8_2), (x8_1, x8_3)]

def fixedT_8_3_opp : List (Fin 8 × Fin 8) :=
  [(x8_4, x8_6), (x8_4, x8_7), (x8_5, x8_6), (x8_5, x8_7), (x8_6, x8_7)]

def tree_8_3_opp_c7 : CertTree 8 :=
  .branch x8_2 x8_6
    (.leaf false [(x8_0, x8_3), (x8_1, x8_4), (x8_2, x8_6)])
    (.branch x8_1 x8_5
       (.branch x8_3 x8_6
          (.leaf false [(x8_0, x8_2), (x8_1, x8_5), (x8_3, x8_6)])
          (.leaf true [(x8_2, x8_5), (x8_3, x8_6), (x8_4, x8_7)]))
       (.leaf true [(x8_1, x8_5), (x8_2, x8_6), (x8_4, x8_7)]))

def tree_8_3_opp : CertTree 8 :=
  .branch x8_1 x8_4
    (.branch x8_2 x8_5
       (.leaf false [(x8_0, x8_3), (x8_1, x8_4), (x8_2, x8_5)])
       tree_8_3_opp_c7)
    (.branch x8_2 x8_5
       (.branch x8_3 x8_6
          (.leaf false [(x8_0, x8_1), (x8_2, x8_5), (x8_3, x8_6)])
          (.leaf true [(x8_1, x8_4), (x8_3, x8_6), (x8_5, x8_7)]))
       (.leaf true [(x8_1, x8_4), (x8_2, x8_5), (x8_6, x8_7)]))

theorem tree_8_3_opp_ok :
    verifyCertTree 3 3 tree_8_3_opp fixedF_8_3_opp fixedT_8_3_opp = true := by
  decide

def fixedF_11_4_opp_c : List (Fin 11 × Fin 11) :=
  [(x11_0, x11_1), (x11_0, x11_2), (x11_0, x11_3), (x11_1, x11_2), (x11_1, x11_3)]

def fixedT_11_4_opp_c : List (Fin 11 × Fin 11) :=
  [(x11_7, x11_9), (x11_7, x11_10), (x11_8, x11_9), (x11_8, x11_10), (x11_9, x11_10)]

def tree_11_4_opp_c_c11 : CertTree 11 :=
  .branch x11_5 x11_7
    (.leaf false [(x11_0, x11_3), (x11_1, x11_4), (x11_2, x11_6), (x11_5, x11_7)])
    (.branch x11_1 x11_6
       (.branch x11_2 x11_7
          (.leaf false [(x11_0, x11_3), (x11_1, x11_6), (x11_2, x11_7), (x11_4, x11_9)])
          (.leaf true [(x11_2, x11_7), (x11_3, x11_8), (x11_5, x11_9), (x11_6, x11_10)]))
       (.leaf true [(x11_1, x11_6), (x11_3, x11_7), (x11_5, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c_c15 : CertTree 11 :=
  .branch x11_3 x11_7
    (.leaf false [(x11_0, x11_1), (x11_2, x11_6), (x11_3, x11_7), (x11_4, x11_9)])
    (.branch x11_3 x11_8
       (.leaf false [(x11_0, x11_1), (x11_2, x11_6), (x11_3, x11_8), (x11_4, x11_9)])
       (.branch x11_1 x11_4
          tree_11_4_opp_c_c11
          (.leaf true [(x11_1, x11_4), (x11_3, x11_7), (x11_5, x11_9), (x11_8, x11_10)])))

def tree_11_4_opp_c_c19 : CertTree 11 :=
  .branch x11_1 x11_5
    (.leaf false [(x11_0, x11_3), (x11_1, x11_5), (x11_2, x11_6), (x11_4, x11_9)])
    (.branch x11_4 x11_6
       (.branch x11_5 x11_9
          (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_6), (x11_5, x11_9)])
          tree_11_4_opp_c_c15)
       (.leaf true [(x11_1, x11_5), (x11_4, x11_6), (x11_7, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c_c32 : CertTree 11 :=
  .branch x11_5 x11_9
    (.leaf false [(x11_0, x11_3), (x11_1, x11_6), (x11_2, x11_7), (x11_5, x11_9)])
    (.branch x11_0 x11_4
       (.branch x11_3 x11_7
          (.leaf false [(x11_0, x11_4), (x11_1, x11_5), (x11_2, x11_6), (x11_3, x11_7)])
          (.leaf true [(x11_1, x11_4), (x11_3, x11_7), (x11_5, x11_9), (x11_8, x11_10)]))
       (.leaf true [(x11_0, x11_4), (x11_5, x11_8), (x11_6, x11_9), (x11_7, x11_10)]))

def tree_11_4_opp_c_c36 : CertTree 11 :=
  .branch x11_1 x11_4
    (.leaf false [(x11_0, x11_3), (x11_1, x11_4), (x11_2, x11_6), (x11_5, x11_7)])
    (.branch x11_2 x11_7
       (.branch x11_5 x11_8
          (.leaf false [(x11_0, x11_3), (x11_1, x11_6), (x11_2, x11_7), (x11_5, x11_8)])
          tree_11_4_opp_c_c32)
       (.leaf true [(x11_1, x11_4), (x11_2, x11_7), (x11_6, x11_8), (x11_9, x11_10)]))

def tree_11_4_opp_c_c46 : CertTree 11 :=
  .branch x11_6 x11_9
    (.branch x11_5 x11_8
       (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_5, x11_8), (x11_6, x11_9)])
       (.branch x11_2 x11_7
          (.leaf false [(x11_0, x11_1), (x11_2, x11_7), (x11_3, x11_8), (x11_6, x11_9)])
          (.leaf true [(x11_0, x11_4), (x11_2, x11_7), (x11_5, x11_8), (x11_9, x11_10)])))
    (.leaf true [(x11_0, x11_4), (x11_5, x11_7), (x11_6, x11_9), (x11_8, x11_10)])

def tree_11_4_opp_c_c58 : CertTree 11 :=
  .branch x11_1 x11_4
    (.branch x11_2 x11_5
       (.branch x11_6 x11_10
          (.leaf false [(x11_0, x11_3), (x11_1, x11_4), (x11_2, x11_5), (x11_6, x11_10)])
          (.leaf true [(x11_3, x11_7), (x11_4, x11_8), (x11_5, x11_9), (x11_6, x11_10)]))
       (.leaf true [(x11_2, x11_5), (x11_3, x11_7), (x11_4, x11_9), (x11_8, x11_10)]))
    (.leaf true [(x11_1, x11_4), (x11_3, x11_7), (x11_5, x11_9), (x11_8, x11_10)])

def tree_11_4_opp_c_c62 : CertTree 11 :=
  .branch x11_5 x11_9
    (.leaf false [(x11_0, x11_3), (x11_1, x11_6), (x11_2, x11_7), (x11_5, x11_9)])
    (.branch x11_0 x11_4
       (.branch x11_3 x11_7
          (.leaf false [(x11_0, x11_4), (x11_1, x11_5), (x11_2, x11_6), (x11_3, x11_7)])
          tree_11_4_opp_c_c58)
       (.leaf true [(x11_0, x11_4), (x11_5, x11_7), (x11_6, x11_8), (x11_9, x11_10)]))

def tree_11_4_opp_c_c73 : CertTree 11 :=
  .branch x11_0 x11_4
    (.leaf false [(x11_0, x11_4), (x11_1, x11_5), (x11_2, x11_6), (x11_3, x11_7)])
    (.branch x11_5 x11_8
       (.branch x11_6 x11_9
          (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_5, x11_8), (x11_6, x11_9)])
          (.leaf true [(x11_0, x11_4), (x11_5, x11_7), (x11_6, x11_9), (x11_8, x11_10)]))
       (.leaf true [(x11_0, x11_4), (x11_2, x11_7), (x11_5, x11_8), (x11_9, x11_10)]))

def tree_11_4_opp_c_c78 : CertTree 11 :=
  .branch x11_6 x11_10
    (.branch x11_2 x11_5
       (.leaf false [(x11_0, x11_3), (x11_1, x11_4), (x11_2, x11_5), (x11_6, x11_10)])
       (.branch x11_3 x11_7
          tree_11_4_opp_c_c73
          (.leaf true [(x11_2, x11_5), (x11_3, x11_7), (x11_4, x11_9), (x11_8, x11_10)])))
    (.leaf true [(x11_2, x11_7), (x11_3, x11_8), (x11_5, x11_9), (x11_6, x11_10)])

def tree_11_4_opp_c_c82 : CertTree 11 :=
  .branch x11_2 x11_7
    (.branch x11_5 x11_8
       (.leaf false [(x11_0, x11_3), (x11_1, x11_6), (x11_2, x11_7), (x11_5, x11_8)])
       (.branch x11_6 x11_8
          (.leaf false [(x11_0, x11_3), (x11_1, x11_5), (x11_2, x11_7), (x11_6, x11_8)])
          tree_11_4_opp_c_c62))
    (.branch x11_1 x11_4
       (.branch x11_5 x11_9
          (.leaf false [(x11_0, x11_3), (x11_1, x11_4), (x11_2, x11_6), (x11_5, x11_9)])
          tree_11_4_opp_c_c78)
       (.leaf true [(x11_1, x11_4), (x11_2, x11_7), (x11_3, x11_8), (x11_9, x11_10)]))

def tree_11_4_opp_c_c84 : CertTree 11 :=
  .branch x11_5 x11_7
    (.branch x11_6 x11_8
       (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_5, x11_7), (x11_6, x11_8)])
       (.branch x11_6 x11_9
          (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_5, x11_7), (x11_6, x11_9)])
          tree_11_4_opp_c_c36))
    (.branch x11_3 x11_8
       (.branch x11_0 x11_4
          (.leaf false [(x11_0, x11_4), (x11_1, x11_5), (x11_2, x11_6), (x11_3, x11_8)])
          tree_11_4_opp_c_c46)
       tree_11_4_opp_c_c82)

def tree_11_4_opp_c_c90 : CertTree 11 :=
  .branch x11_1 x11_6
    tree_11_4_opp_c_c84
    (.branch x11_0 x11_4
       (.branch x11_3 x11_7
          (.leaf false [(x11_0, x11_4), (x11_1, x11_5), (x11_2, x11_6), (x11_3, x11_7)])
          (.leaf true [(x11_1, x11_6), (x11_3, x11_7), (x11_4, x11_9), (x11_8, x11_10)]))
       (.leaf true [(x11_0, x11_4), (x11_1, x11_6), (x11_7, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c_c99 : CertTree 11 :=
  .branch x11_6 x11_9
    (.leaf false [(x11_0, x11_1), (x11_2, x11_7), (x11_3, x11_8), (x11_6, x11_9)])
    (.branch x11_3 x11_7
       (.branch x11_4 x11_8
          (.leaf false [(x11_0, x11_1), (x11_2, x11_6), (x11_3, x11_7), (x11_4, x11_8)])
          (.leaf true [(x11_1, x11_5), (x11_4, x11_8), (x11_6, x11_9), (x11_7, x11_10)]))
       (.leaf true [(x11_1, x11_5), (x11_3, x11_7), (x11_4, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c_c104 : CertTree 11 :=
  .branch x11_5 x11_9
    (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_6), (x11_5, x11_9)])
    (.branch x11_2 x11_7
       (.branch x11_3 x11_8
          tree_11_4_opp_c_c99
          (.leaf true [(x11_1, x11_5), (x11_3, x11_8), (x11_4, x11_9), (x11_7, x11_10)]))
       (.leaf true [(x11_1, x11_5), (x11_2, x11_7), (x11_4, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c_c108 : CertTree 11 :=
  .branch x11_4 x11_9
    (.branch x11_6 x11_10
       (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_9), (x11_6, x11_10)])
       tree_11_4_opp_c_c19)
    (.branch x11_1 x11_5
       (.branch x11_4 x11_8
          (.leaf false [(x11_0, x11_3), (x11_1, x11_5), (x11_2, x11_6), (x11_4, x11_8)])
          tree_11_4_opp_c_c90)
       (.branch x11_4 x11_6
          tree_11_4_opp_c_c104
          (.leaf true [(x11_1, x11_5), (x11_4, x11_6), (x11_7, x11_9), (x11_8, x11_10)])))

def tree_11_4_opp_c_c118 : CertTree 11 :=
  .branch x11_4 x11_9
    (.branch x11_6 x11_10
       (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_9), (x11_6, x11_10)])
       (.branch x11_3 x11_7
          (.leaf false [(x11_0, x11_2), (x11_1, x11_5), (x11_3, x11_7), (x11_4, x11_9)])
          (.leaf true [(x11_2, x11_6), (x11_3, x11_7), (x11_4, x11_8), (x11_9, x11_10)])))
    (.leaf true [(x11_2, x11_6), (x11_3, x11_8), (x11_4, x11_9), (x11_7, x11_10)])

def tree_11_4_opp_c_c121 : CertTree 11 :=
  .branch x11_4 x11_6
    (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_6), (x11_5, x11_9)])
    (.branch x11_4 x11_8
       (.leaf false [(x11_0, x11_2), (x11_1, x11_3), (x11_4, x11_8), (x11_5, x11_9)])
       (.branch x11_3 x11_8
          (.leaf false [(x11_0, x11_2), (x11_1, x11_4), (x11_3, x11_8), (x11_5, x11_9)])
          tree_11_4_opp_c_c118))

def tree_11_4_opp_c_c127 : CertTree 11 :=
  .branch x11_5 x11_9
    tree_11_4_opp_c_c121
    (.branch x11_3 x11_7
       (.branch x11_4 x11_8
          (.leaf false [(x11_0, x11_2), (x11_1, x11_5), (x11_3, x11_7), (x11_4, x11_8)])
          (.leaf true [(x11_2, x11_6), (x11_4, x11_8), (x11_5, x11_9), (x11_7, x11_10)]))
       (.leaf true [(x11_2, x11_6), (x11_3, x11_7), (x11_5, x11_9), (x11_8, x11_10)]))

def tree_11_4_opp_c : CertTree 11 :=
  .branch x11_2 x11_6
    tree_11_4_opp_c_c108
    (.branch x11_1 x11_4
       (.branch x11_1 x11_5
          tree_11_4_opp_c_c127
          (.leaf true [(x11_1, x11_5), (x11_2, x11_6), (x11_7, x11_9), (x11_8, x11_10)]))
       (.leaf true [(x11_1, x11_4), (x11_2, x11_6), (x11_7, x11_9), (x11_8, x11_10)]))

theorem tree_11_4_opp_c_ok :
    verifyCertTree 4 4 tree_11_4_opp_c fixedF_11_4_opp_c fixedT_11_4_opp_c = true := by
  decide

def fixedF_14_5_same : List (Fin 14 × Fin 14) :=
  [
    (x14_0, x14_1), (x14_0, x14_2), (x14_0, x14_3), (x14_1, x14_2),
    (x14_1, x14_3), (x14_2, x14_3), (x14_10, x14_11), (x14_10, x14_12),
    (x14_10, x14_13), (x14_11, x14_12), (x14_11, x14_13), (x14_12, x14_13)
  ]

def fixedT_14_5_same : List (Fin 14 × Fin 14) :=
  [
    (x14_4, x14_5), (x14_4, x14_6), (x14_4, x14_7), (x14_4, x14_8),
    (x14_4, x14_9), (x14_5, x14_6), (x14_5, x14_7), (x14_5, x14_8),
    (x14_5, x14_9), (x14_6, x14_7), (x14_6, x14_8), (x14_6, x14_9),
    (x14_7, x14_8), (x14_7, x14_9), (x14_8, x14_9)
  ]

def tree_14_5_same_c16 : CertTree 14 :=
  .branch x14_7 x14_12
    (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_6, x14_10),
       (x14_7, x14_12), (x14_11, x14_13)])
    (.branch x14_5 x14_10
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_10),
             (x14_6, x14_11), (x14_12, x14_13)])
          (.leaf true [(x14_2, x14_5), (x14_3, x14_8), (x14_4, x14_9),
             (x14_6, x14_11), (x14_7, x14_12)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_8),
          (x14_5, x14_10), (x14_9, x14_12)]))

def tree_14_5_same_c21 : CertTree 14 :=
  .branch x14_6 x14_10
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)])
       (.branch x14_1 x14_5
          tree_14_5_same_c16
          (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)])))
    (.leaf true [(x14_2, x14_5), (x14_3, x14_8), (x14_4, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])

def tree_14_5_same_c24 : CertTree 14 :=
  .branch x14_7 x14_11
    (.branch x14_6 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)])
       (.branch x14_8 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])
          (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_9),
             (x14_6, x14_10), (x14_8, x14_12)])))
    (.branch x14_0 x14_4
       tree_14_5_same_c21
       (.leaf true [(x14_0, x14_4), (x14_2, x14_5), (x14_3, x14_8),
          (x14_6, x14_9), (x14_7, x14_11)]))

def tree_14_5_same_c27 : CertTree 14 :=
  .branch x14_2 x14_6
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_10, x14_12), (x14_11, x14_13)])
    (.branch x14_3 x14_7
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_10, x14_12), (x14_11, x14_13)])
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)])
          tree_14_5_same_c24))

def tree_14_5_same_c36 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_10),
       (x14_9, x14_12), (x14_11, x14_13)])
    (.branch x14_2 x14_5
       (.branch x14_3 x14_6
          (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_6),
             (x14_10, x14_12), (x14_11, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_8),
          (x14_7, x14_11), (x14_9, x14_12)]))

def tree_14_5_same_c46 : CertTree 14 :=
  .branch x14_2 x14_6
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_10, x14_12), (x14_11, x14_13)])
    (.branch x14_7 x14_10
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_7, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_5, x14_7), (x14_6, x14_10),
             (x14_8, x14_11), (x14_9, x14_12)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_9),
          (x14_7, x14_10), (x14_8, x14_12)]))

def tree_14_5_same_c50 : CertTree 14 :=
  .branch x14_8 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_7, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)])
       (.branch x14_3 x14_7
          tree_14_5_same_c46
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
             (x14_6, x14_10), (x14_8, x14_12)])))

def tree_14_5_same_c59 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_8, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])
    (.branch x14_2 x14_5
       (.branch x14_3 x14_6
          (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_6),
             (x14_10, x14_12), (x14_11, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_8),
          (x14_7, x14_11), (x14_9, x14_12)]))

def tree_14_5_same_c63 : CertTree 14 :=
  .branch x14_2 x14_7
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])
    (.branch x14_8 x14_11
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_7, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)])
          tree_14_5_same_c59)
       (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)]))

def tree_14_5_same_c67 : CertTree 14 :=
  .branch x14_6 x14_10
    (.branch x14_7 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)])
       tree_14_5_same_c36)
    (.branch x14_7 x14_11
       tree_14_5_same_c50
       (.branch x14_3 x14_8
          tree_14_5_same_c63
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])))

def tree_14_5_same : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_2 x14_5
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
          (x14_10, x14_12), (x14_11, x14_13)])
       tree_14_5_same_c27)
    tree_14_5_same_c67

theorem tree_14_5_same_ok :
    verifyCertTree 5 5 tree_14_5_same fixedF_14_5_same fixedT_14_5_same = true := by
  decide

def fixedF_14_5_opp : List (Fin 14 × Fin 14) :=
  [
    (x14_0, x14_1), (x14_0, x14_2), (x14_0, x14_3), (x14_1, x14_2),
    (x14_1, x14_3), (x14_2, x14_3)
  ]

def fixedT_14_5_opp : List (Fin 14 × Fin 14) :=
  [
    (x14_10, x14_11), (x14_10, x14_12), (x14_10, x14_13), (x14_11, x14_12),
    (x14_11, x14_13), (x14_12, x14_13)
  ]

def tree_14_5_opp_c10 : CertTree 14 :=
  .branch x14_3 x14_8
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
       (x14_4, x14_9), (x14_7, x14_11)])
    (.branch x14_8 x14_12
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_7, x14_11), (x14_8, x14_12)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_7, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_5), (x14_3, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c13 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_8), (x14_7, x14_11)])
       (.branch x14_1 x14_5
          (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
             (x14_4, x14_9), (x14_7, x14_11)])
          tree_14_5_opp_c10))

def tree_14_5_opp_c27 : CertTree 14 :=
  .branch x14_2 x14_7
    (.branch x14_4 x14_8
       (.branch x14_5 x14_9
          (.leaf false [(x14_0, x14_3), (x14_1, x14_6), (x14_2, x14_7),
             (x14_4, x14_8), (x14_5, x14_9)])
          (.leaf true [(x14_3, x14_7), (x14_5, x14_9), (x14_6, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_3, x14_7), (x14_4, x14_8), (x14_6, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_6, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c32 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_10), (x14_9, x14_12)])
    (.branch x14_1 x14_5
       (.branch x14_1 x14_6
          tree_14_5_opp_c27
          (.leaf true [(x14_1, x14_6), (x14_3, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_3, x14_7), (x14_6, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c35 : CertTree 14 :=
  .branch x14_8 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_5, x14_10), (x14_8, x14_12)])
    (.branch x14_3 x14_7
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_9), (x14_5, x14_10)])
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
             (x14_4, x14_9), (x14_5, x14_10)])
          tree_14_5_opp_c32))

def tree_14_5_opp_c50 : CertTree 14 :=
  .branch x14_3 x14_7
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_4, x14_9), (x14_8, x14_12)])
    (.branch x14_9 x14_12
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_6),
             (x14_8, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_3, x14_7), (x14_5, x14_9), (x14_6, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_3, x14_7), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c54 : CertTree 14 :=
  .branch x14_5 x14_9
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_9), (x14_8, x14_12)])
    (.branch x14_7 x14_9
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_7, x14_9), (x14_8, x14_12)])
       (.branch x14_4 x14_6
          tree_14_5_opp_c50
          (.leaf true [(x14_1, x14_5), (x14_4, x14_6), (x14_7, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c57 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_8, x14_12)])
    (.branch x14_5 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_7), (x14_8, x14_12)])
       (.branch x14_1 x14_5
          (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
             (x14_4, x14_9), (x14_8, x14_12)])
          tree_14_5_opp_c54))

def tree_14_5_opp_c68 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_6, x14_10), (x14_9, x14_12)])
    (.branch x14_2 x14_7
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_10)])
          (.leaf true [(x14_1, x14_5), (x14_3, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_2, x14_7), (x14_8, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c71 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_8, x14_11)])
    (.branch x14_1 x14_5
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
          (x14_4, x14_9), (x14_6, x14_10)])
       (.branch x14_5 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_9), (x14_6, x14_10)])
          tree_14_5_opp_c68))

def tree_14_5_opp_c83 : CertTree 14 :=
  .branch x14_7 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_11),
       (x14_7, x14_12), (x14_9, x14_13)])
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_8), (x14_9, x14_13)])
       (.branch x14_0 x14_4
          (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
             (x14_3, x14_8), (x14_9, x14_13)])
          (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c88 : CertTree 14 :=
  .branch x14_4 x14_7
    (.branch x14_0 x14_5
       (.leaf false [(x14_0, x14_5), (x14_1, x14_6), (x14_2, x14_7),
          (x14_3, x14_8), (x14_4, x14_9)])
       (.branch x14_9 x14_13
          tree_14_5_opp_c83
          (.leaf true [(x14_0, x14_5), (x14_6, x14_10), (x14_7, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)])))
    (.leaf true [(x14_4, x14_7), (x14_5, x14_9), (x14_6, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c92 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_6, x14_11), (x14_9, x14_12)])
    (.branch x14_4 x14_8
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_11)])
          tree_14_5_opp_c88)
       (.leaf true [(x14_1, x14_5), (x14_4, x14_8), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c97 : CertTree 14 :=
  .branch x14_2 x14_7
    (.branch x14_3 x14_8
       (.branch x14_1 x14_5
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_11)])
          tree_14_5_opp_c92)
       (.leaf true [(x14_3, x14_8), (x14_5, x14_9), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))
    (.leaf true [(x14_2, x14_7), (x14_5, x14_9), (x14_6, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c113 : CertTree 14 :=
  .branch x14_9 x14_13
    (.branch x14_4 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
          (x14_4, x14_7), (x14_9, x14_13)])
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_9, x14_13)])
          (.leaf true [(x14_4, x14_7), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_3, x14_8), (x14_5, x14_10), (x14_6, x14_11),
       (x14_7, x14_12), (x14_9, x14_13)])

def tree_14_5_opp_c120 : CertTree 14 :=
  .branch x14_2 x14_7
    (.branch x14_3 x14_8
       (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
          (x14_3, x14_8), (x14_5, x14_9)])
       tree_14_5_opp_c113)
    (.branch x14_6 x14_9
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_2, x14_7), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c125 : CertTree 14 :=
  .branch x14_1 x14_5
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
          (x14_3, x14_7), (x14_9, x14_12)])
       (.branch x14_1 x14_6
          tree_14_5_opp_c120
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))
    (.leaf true [(x14_1, x14_5), (x14_4, x14_8), (x14_6, x14_10),
       (x14_7, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c128 : CertTree 14 :=
  .branch x14_7 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_9), (x14_7, x14_12)])
    (.branch x14_6 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_9), (x14_6, x14_12)])
       (.branch x14_8 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_9), (x14_8, x14_10)])
          tree_14_5_opp_c125))

def tree_14_5_opp_c137 : CertTree 14 :=
  .branch x14_4 x14_7
    (.branch x14_0 x14_5
       (.leaf false [(x14_0, x14_5), (x14_1, x14_6), (x14_2, x14_7),
          (x14_3, x14_8), (x14_4, x14_9)])
       (.branch x14_9 x14_13
          (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
             (x14_3, x14_8), (x14_9, x14_13)])
          (.leaf true [(x14_0, x14_5), (x14_6, x14_10), (x14_7, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)])))
    (.leaf true [(x14_4, x14_7), (x14_5, x14_9), (x14_6, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c142 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_4 x14_8
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_11)])
          tree_14_5_opp_c137)
       (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))
    (.leaf true [(x14_3, x14_8), (x14_5, x14_9), (x14_6, x14_10),
       (x14_7, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c147 : CertTree 14 :=
  .branch x14_5 x14_9
    (.branch x14_4 x14_8
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_9)])
       tree_14_5_opp_c128)
    (.branch x14_1 x14_6
       (.branch x14_2 x14_7
          tree_14_5_opp_c142
          (.leaf true [(x14_2, x14_7), (x14_5, x14_9), (x14_6, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_6), (x14_5, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c154 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_7), (x14_9, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_6 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c158 : CertTree 14 :=
  .branch x14_6 x14_11
    (.branch x14_5 x14_9
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_9), (x14_6, x14_11)])
       (.branch x14_1 x14_6
          tree_14_5_opp_c97
          (.leaf true [(x14_1, x14_6), (x14_5, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))
    (.branch x14_0 x14_4
       tree_14_5_opp_c147
       (.branch x14_5 x14_7
          tree_14_5_opp_c154
          (.leaf true [(x14_0, x14_4), (x14_5, x14_7), (x14_6, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c168 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
       (x14_6, x14_11), (x14_9, x14_12)])
    (.branch x14_2 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_7),
          (x14_4, x14_8), (x14_6, x14_11)])
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_11)])
          (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c172 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
       (x14_4, x14_8), (x14_9, x14_13)])
    (.branch x14_6 x14_11
       (.branch x14_5 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_5, x14_9), (x14_6, x14_11)])
          tree_14_5_opp_c168)
       (.leaf true [(x14_3, x14_7), (x14_5, x14_10), (x14_6, x14_11),
          (x14_8, x14_12), (x14_9, x14_13)]))

def tree_14_5_opp_c181 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_8, x14_11)])
    (.branch x14_2 x14_7
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_10)])
          (.leaf true [(x14_1, x14_5), (x14_3, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_2, x14_7), (x14_8, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c185 : CertTree 14 :=
  .branch x14_5 x14_9
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
       (x14_5, x14_9), (x14_6, x14_11)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
          (x14_6, x14_11), (x14_9, x14_12)])
       (.branch x14_6 x14_10
          tree_14_5_opp_c181
          (.leaf true [(x14_1, x14_5), (x14_3, x14_7), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c195 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_6 x14_11
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
             (x14_6, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_3, x14_7), (x14_4, x14_8), (x14_5, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_3, x14_7), (x14_4, x14_8), (x14_5, x14_10),
          (x14_6, x14_11), (x14_12, x14_13)]))
    (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c196 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_1 x14_5
       tree_14_5_opp_c172
       (.branch x14_6 x14_11
          tree_14_5_opp_c185
          (.leaf true [(x14_1, x14_5), (x14_3, x14_7), (x14_6, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))
    tree_14_5_opp_c195

def tree_14_5_opp_c198 : CertTree 14 :=
  .branch x14_8 x14_12
    (.branch x14_5 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_5, x14_11), (x14_8, x14_12)])
       tree_14_5_opp_c57)
    (.branch x14_3 x14_7
       (.branch x14_6 x14_10
          tree_14_5_opp_c71
          tree_14_5_opp_c158)
       tree_14_5_opp_c196)

def tree_14_5_opp_c199 : CertTree 14 :=
  .branch x14_5 x14_10
    (.branch x14_6 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_5, x14_10), (x14_6, x14_11)])
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_11)])
          tree_14_5_opp_c35))
    tree_14_5_opp_c198

def tree_14_5_opp_c212 : CertTree 14 :=
  .branch x14_5 x14_8
    (.branch x14_5 x14_9
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_6, x14_11), (x14_8, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_10),
             (x14_6, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c215 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_8, x14_12)])
    (.branch x14_1 x14_5
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
          (x14_4, x14_9), (x14_8, x14_12)])
       (.branch x14_3 x14_7
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_9), (x14_8, x14_12)])
          tree_14_5_opp_c212))

def tree_14_5_opp_c229 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_6 x14_10
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_6, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c234 : CertTree 14 :=
  .branch x14_5 x14_8
    (.branch x14_5 x14_9
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
             (x14_4, x14_9), (x14_5, x14_10)])
          tree_14_5_opp_c229)
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c237 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_5, x14_10), (x14_8, x14_11)])
       (.branch x14_3 x14_7
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_9), (x14_5, x14_10)])
          tree_14_5_opp_c234))

def tree_14_5_opp_c250 : CertTree 14 :=
  .branch x14_2 x14_7
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_4, x14_9), (x14_6, x14_10)])
    (.branch x14_5 x14_8
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_8, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c254 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
       (x14_4, x14_9), (x14_7, x14_11)])
    (.branch x14_6 x14_10
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_6, x14_10), (x14_8, x14_11)])
          tree_14_5_opp_c250)
       (.leaf true [(x14_1, x14_5), (x14_4, x14_8), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c268 : CertTree 14 :=
  .branch x14_3 x14_6
    (.branch x14_7 x14_12
       (.branch x14_9 x14_13
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_11),
             (x14_7, x14_12), (x14_9, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_10), (x14_5, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_11),
          (x14_7, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c272 : CertTree 14 :=
  .branch x14_6 x14_9
    (.branch x14_5 x14_11
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_11), (x14_9, x14_12)])
       (.branch x14_3 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_10),
             (x14_6, x14_11), (x14_9, x14_12)])
          tree_14_5_opp_c268))
    (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c277 : CertTree 14 :=
  .branch x14_9 x14_12
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
          (x14_6, x14_10), (x14_9, x14_12)])
       (.branch x14_2 x14_7
          tree_14_5_opp_c272
          (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_7, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c280 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)])
       (.branch x14_1 x14_5
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
             (x14_4, x14_9), (x14_6, x14_10)])
          tree_14_5_opp_c277))

def tree_14_5_opp_c289 : CertTree 14 :=
  .branch x14_2 x14_7
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_10),
       (x14_6, x14_11), (x14_9, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_6, x14_10), (x14_7, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c294 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_11),
       (x14_7, x14_12), (x14_9, x14_13)])
    (.branch x14_3 x14_9
       (.branch x14_3 x14_10
          tree_14_5_opp_c289
          (.leaf true [(x14_1, x14_4), (x14_3, x14_10), (x14_5, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c299 : CertTree 14 :=
  .branch x14_5 x14_11
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_11), (x14_9, x14_12)])
    (.branch x14_3 x14_6
       (.branch x14_7 x14_12
          tree_14_5_opp_c294
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_11),
             (x14_7, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c303 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_1 x14_5
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
          (x14_4, x14_9), (x14_6, x14_11)])
       tree_14_5_opp_c254)
    (.branch x14_6 x14_10
       tree_14_5_opp_c280
       (.branch x14_9 x14_12
          tree_14_5_opp_c299
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c314 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_11), (x14_9, x14_12)])
    (.branch x14_6 x14_10
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c318 : CertTree 14 :=
  .branch x14_5 x14_11
    (.branch x14_3 x14_8
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
          (x14_5, x14_11), (x14_7, x14_12)])
       (.branch x14_8 x14_13
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_11), (x14_8, x14_13)])
          tree_14_5_opp_c314))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c323 : CertTree 14 :=
  .branch x14_6 x14_9
    (.branch x14_7 x14_12
       (.branch x14_3 x14_6
          (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_6),
             (x14_7, x14_12), (x14_9, x14_13)])
          tree_14_5_opp_c318)
       (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_11),
          (x14_7, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c328 : CertTree 14 :=
  .branch x14_9 x14_13
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_8), (x14_9, x14_13)])
       (.branch x14_2 x14_7
          tree_14_5_opp_c323
          (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_5, x14_10), (x14_6, x14_11),
       (x14_8, x14_12), (x14_9, x14_13)])

def tree_14_5_opp_c332 : CertTree 14 :=
  .branch x14_8 x14_10
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_9), (x14_8, x14_10)])
    (.branch x14_6 x14_11
       tree_14_5_opp_c303
       (.branch x14_2 x14_5
          tree_14_5_opp_c328
          (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c339 : CertTree 14 :=
  .branch x14_5 x14_9
    (.branch x14_4 x14_8
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_9)])
       tree_14_5_opp_c332)
    (.branch x14_3 x14_8
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
             (x14_4, x14_9), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c347 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c352 : CertTree 14 :=
  .branch x14_4 x14_8
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
       (x14_5, x14_9), (x14_6, x14_11)])
    (.branch x14_2 x14_5
       (.branch x14_6 x14_10
          tree_14_5_opp_c347
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_6, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c358 : CertTree 14 :=
  .branch x14_5 x14_8
    (.branch x14_5 x14_9
       (.branch x14_6 x14_11
          tree_14_5_opp_c352
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_10),
             (x14_6, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c361 : CertTree 14 :=
  .branch x14_8 x14_12
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_5, x14_10), (x14_8, x14_12)])
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_11), (x14_8, x14_12)])
          tree_14_5_opp_c215))
    (.branch x14_5 x14_10
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_6, x14_11)])
          tree_14_5_opp_c237)
       (.branch x14_3 x14_7
          tree_14_5_opp_c339
          tree_14_5_opp_c358))

def tree_14_5_opp_c362 : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_7 x14_11
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c13)
       tree_14_5_opp_c199)
    tree_14_5_opp_c361

def tree_14_5_opp_c373 : CertTree 14 :=
  .branch x14_3 x14_7
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_6, x14_10), (x14_9, x14_12)])
    (.branch x14_4 x14_10
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_10),
             (x14_5, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c378 : CertTree 14 :=
  .branch x14_5 x14_8
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
       (x14_6, x14_10), (x14_9, x14_12)])
    (.branch x14_0 x14_4
       (.branch x14_1 x14_4
          tree_14_5_opp_c373
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_2, x14_6), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c381 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)])
       (.branch x14_8 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_6, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c378))

def tree_14_5_opp_c391 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
       (x14_8, x14_11), (x14_9, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c396 : CertTree 14 :=
  .branch x14_1 x14_4
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_5, x14_11), (x14_9, x14_12)])
    (.branch x14_3 x14_9
       (.branch x14_5 x14_7
          tree_14_5_opp_c391
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_3, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c400 : CertTree 14 :=
  .branch x14_8 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_5, x14_11), (x14_8, x14_12)])
    (.branch x14_4 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_10),
          (x14_5, x14_11), (x14_9, x14_12)])
       (.branch x14_3 x14_7
          tree_14_5_opp_c396
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c410 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_10),
       (x14_8, x14_11), (x14_9, x14_12)])
    (.branch x14_5 x14_7
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
          (x14_8, x14_11), (x14_9, x14_12)])
       (.branch x14_1 x14_4
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_8, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c413 : CertTree 14 :=
  .branch x14_5 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_5, x14_10), (x14_8, x14_11)])
    (.branch x14_4 x14_6
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_6),
          (x14_8, x14_11), (x14_9, x14_12)])
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_7, x14_10), (x14_8, x14_11)])
          tree_14_5_opp_c410))

def tree_14_5_opp_c426 : CertTree 14 :=
  .branch x14_3 x14_9
    (.branch x14_5 x14_7
       (.branch x14_6 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
             (x14_6, x14_9), (x14_8, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_6, x14_9), (x14_7, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_3, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c430 : CertTree 14 :=
  .branch x14_5 x14_9
    (.branch x14_7 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
          (x14_5, x14_9), (x14_7, x14_11)])
       (.branch x14_1 x14_4
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_9), (x14_8, x14_12)])
          tree_14_5_opp_c426))
    (.leaf true [(x14_2, x14_6), (x14_5, x14_9), (x14_7, x14_10),
       (x14_8, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c434 : CertTree 14 :=
  .branch x14_1 x14_5
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
       (x14_4, x14_8), (x14_9, x14_12)])
    (.branch x14_8 x14_12
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c430)
       (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_7, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c449 : CertTree 14 :=
  .branch x14_0 x14_4
    (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_7),
       (x14_3, x14_8), (x14_9, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_6 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_2, x14_6), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c453 : CertTree 14 :=
  .branch x14_6 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_5, x14_9), (x14_6, x14_12)])
    (.branch x14_2 x14_7
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
             (x14_4, x14_9), (x14_5, x14_10)])
          tree_14_5_opp_c449)
       (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_5, x14_11),
          (x14_6, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c458 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
       (x14_4, x14_9), (x14_7, x14_11)])
    (.branch x14_1 x14_4
       (.branch x14_5 x14_9
          tree_14_5_opp_c453
          (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c462 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
       (x14_4, x14_10), (x14_9, x14_12)])
    (.branch x14_3 x14_8
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_11)])
          tree_14_5_opp_c458)
       (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_4, x14_10),
          (x14_5, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c466 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_6 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
          (x14_6, x14_11), (x14_9, x14_12)])
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_7, x14_10), (x14_9, x14_12)])
          tree_14_5_opp_c434))
    (.branch x14_1 x14_5
       (.branch x14_8 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
             (x14_4, x14_9), (x14_8, x14_12)])
          tree_14_5_opp_c462)
       (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c474 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_10),
       (x14_8, x14_11), (x14_9, x14_12)])
    (.branch x14_8 x14_12
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_12)])
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c478 : CertTree 14 :=
  .branch x14_5 x14_11
    tree_14_5_opp_c400
    (.branch x14_3 x14_7
       (.branch x14_8 x14_11
          tree_14_5_opp_c413
          tree_14_5_opp_c466)
       (.branch x14_4 x14_10
          tree_14_5_opp_c474
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_10),
             (x14_5, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c487 : CertTree 14 :=
  .branch x14_5 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
       (x14_5, x14_11), (x14_8, x14_12)])
    (.branch x14_6 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_6, x14_10), (x14_8, x14_12)])
       (.branch x14_3 x14_7
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
             (x14_4, x14_9), (x14_8, x14_12)])
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c497 : CertTree 14 :=
  .branch x14_3 x14_8
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
       (x14_4, x14_9), (x14_7, x14_11)])
    (.branch x14_5 x14_9
       (.branch x14_4 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_5, x14_9), (x14_7, x14_11)])
          (.leaf true [(x14_2, x14_6), (x14_4, x14_8), (x14_5, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c511 : CertTree 14 :=
  .branch x14_2 x14_7
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_4, x14_9), (x14_5, x14_10)])
    (.branch x14_4 x14_8
       (.branch x14_1 x14_6
          (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_10)])
          (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c516 : CertTree 14 :=
  .branch x14_0 x14_5
    (.branch x14_5 x14_10
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_11)])
          tree_14_5_opp_c511)
       (.leaf true [(x14_2, x14_6), (x14_5, x14_10), (x14_7, x14_11),
          (x14_8, x14_12), (x14_9, x14_13)]))
    (.leaf true [(x14_0, x14_5), (x14_6, x14_10), (x14_7, x14_11),
       (x14_8, x14_12), (x14_9, x14_13)])

def tree_14_5_opp_c520 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
       (x14_4, x14_9), (x14_6, x14_10)])
    (.branch x14_9 x14_13
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_8), (x14_9, x14_13)])
       (.branch x14_0 x14_4
          tree_14_5_opp_c516
          (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c528 : CertTree 14 :=
  .branch x14_5 x14_11
    (.branch x14_5 x14_10
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_11)])
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_5, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c533 : CertTree 14 :=
  .branch x14_5 x14_8
    (.branch x14_3 x14_7
       (.branch x14_6 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          tree_14_5_opp_c520)
       (.branch x14_4 x14_10
          tree_14_5_opp_c528
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_2, x14_6), (x14_5, x14_8), (x14_7, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c538 : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_3 x14_8
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_8),
             (x14_4, x14_9), (x14_6, x14_11)])
          tree_14_5_opp_c533)
       (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_7, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c539 : CertTree 14 :=
  .branch x14_7 x14_11
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
          (x14_5, x14_10), (x14_7, x14_11)])
       (.branch x14_6 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c497))
    tree_14_5_opp_c538

def tree_14_5_opp_c547 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_7 x14_10
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_7, x14_10), (x14_8, x14_11)])
          (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_7, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c548 : CertTree 14 :=
  .branch x14_1 x14_5
    (.branch x14_8 x14_12
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_9),
             (x14_5, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c487)
       tree_14_5_opp_c539)
    tree_14_5_opp_c547

def tree_14_5_opp_c550 : CertTree 14 :=
  .branch x14_2 x14_6
    tree_14_5_opp_c362
    (.branch x14_9 x14_12
       (.branch x14_6 x14_10
          tree_14_5_opp_c381
          tree_14_5_opp_c478)
       tree_14_5_opp_c548)

def tree_14_5_opp_c563 : CertTree 14 :=
  .branch x14_6 x14_10
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_6, x14_10),
       (x14_7, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c567 : CertTree 14 :=
  .branch x14_1 x14_4
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_9), (x14_8, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_9),
             (x14_5, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c563)
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c572 : CertTree 14 :=
  .branch x14_5 x14_10
    (.branch x14_8 x14_12
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_7, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c567)
       (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_6, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_5, x14_10),
       (x14_6, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c576 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
       (x14_5, x14_9), (x14_7, x14_11)])
    (.branch x14_3 x14_7
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_9)])
       (.branch x14_2 x14_5
          tree_14_5_opp_c572
          (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c589 : CertTree 14 :=
  .branch x14_9 x14_12
    (.branch x14_6 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
          (x14_6, x14_10), (x14_9, x14_12)])
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)])))
    (.leaf true [(x14_3, x14_7), (x14_4, x14_8), (x14_6, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c594 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_5 x14_10
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_9),
             (x14_5, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c589)
       (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_10),
          (x14_6, x14_11), (x14_12, x14_13)]))
    (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c598 : CertTree 14 :=
  .branch x14_1 x14_4
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_9), (x14_8, x14_12)])
    (.branch x14_3 x14_7
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_9), (x14_8, x14_12)])
       (.branch x14_5 x14_8
          tree_14_5_opp_c594
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c614 : CertTree 14 :=
  .branch x14_2 x14_7
    (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
       (x14_3, x14_8), (x14_5, x14_9)])
    (.branch x14_6 x14_9
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_2, x14_7), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c624 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_7), (x14_9, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_6 x14_9
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c627 : CertTree 14 :=
  .branch x14_0 x14_4
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
          (x14_3, x14_7), (x14_9, x14_12)])
       (.branch x14_1 x14_6
          tree_14_5_opp_c614
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))
    (.branch x14_5 x14_7
       tree_14_5_opp_c624
       (.leaf true [(x14_0, x14_4), (x14_5, x14_7), (x14_6, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c632 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_7 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_8),
          (x14_5, x14_9), (x14_7, x14_11)])
       (.branch x14_2 x14_5
          tree_14_5_opp_c627
          (.leaf true [(x14_2, x14_5), (x14_4, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))
    (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_6, x14_11),
       (x14_7, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c635 : CertTree 14 :=
  .branch x14_6 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_5, x14_9), (x14_6, x14_11)])
    (.branch x14_6 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_9), (x14_6, x14_12)])
       (.branch x14_8 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_9), (x14_8, x14_10)])
          tree_14_5_opp_c632))

def tree_14_5_opp_c645 : CertTree 14 :=
  .branch x14_6 x14_11
    (.branch x14_2 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_7),
          (x14_5, x14_10), (x14_6, x14_11)])
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_8),
             (x14_5, x14_10), (x14_6, x14_11)])
          (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_6, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c649 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_10), (x14_9, x14_12)])
       (.branch x14_1 x14_6
          tree_14_5_opp_c645
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c654 : CertTree 14 :=
  .branch x14_3 x14_7
    (.branch x14_6 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_9), (x14_6, x14_10)])
       tree_14_5_opp_c635)
    (.branch x14_2 x14_5
       (.branch x14_5 x14_10
          tree_14_5_opp_c649
          (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_5, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c670 : CertTree 14 :=
  .branch x14_6 x14_11
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_6, x14_11), (x14_9, x14_12)])
    (.branch x14_3 x14_6
       (.branch x14_7 x14_12
          (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_6),
             (x14_7, x14_12), (x14_9, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_11),
             (x14_7, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c673 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
       (x14_4, x14_10), (x14_9, x14_12)])
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_10), (x14_9, x14_12)])
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_11), (x14_9, x14_12)])
          tree_14_5_opp_c670))

def tree_14_5_opp_c678 : CertTree 14 :=
  .branch x14_5 x14_8
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_8), (x14_9, x14_13)])
    (.branch x14_6 x14_9
       (.branch x14_9 x14_12
          tree_14_5_opp_c673
          (.leaf true [(x14_4, x14_7), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c683 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_9 x14_13
       (.branch x14_4 x14_7
          (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
             (x14_4, x14_7), (x14_9, x14_13)])
          tree_14_5_opp_c678)
       (.leaf true [(x14_1, x14_4), (x14_6, x14_10), (x14_7, x14_11),
          (x14_8, x14_12), (x14_9, x14_13)]))
    (.leaf true [(x14_2, x14_5), (x14_4, x14_9), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c687 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
       (x14_5, x14_9), (x14_6, x14_10)])
    (.branch x14_7 x14_11
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
          (x14_5, x14_9), (x14_7, x14_11)])
       (.branch x14_3 x14_9
          tree_14_5_opp_c683
          (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c697 : CertTree 14 :=
  .branch x14_6 x14_11
    (.branch x14_9 x14_13
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_11),
          (x14_7, x14_12), (x14_9, x14_13)])
       (.branch x14_3 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_10),
             (x14_6, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_10), (x14_5, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)])))
    (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
       (x14_6, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c703 : CertTree 14 :=
  .branch x14_7 x14_12
    (.branch x14_3 x14_9
       (.branch x14_6 x14_12
          tree_14_5_opp_c697
          (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
             (x14_6, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_11),
       (x14_7, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c707 : CertTree 14 :=
  .branch x14_5 x14_10
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_10), (x14_9, x14_12)])
    (.branch x14_5 x14_11
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_11), (x14_9, x14_12)])
       (.branch x14_3 x14_6
          tree_14_5_opp_c703
          (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c714 : CertTree 14 :=
  .branch x14_9 x14_12
    (.branch x14_4 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
          (x14_4, x14_10), (x14_9, x14_12)])
       tree_14_5_opp_c707)
    (.branch x14_6 x14_10
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c723 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_8), (x14_9, x14_13)])
    (.branch x14_9 x14_12
       (.branch x14_6 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_6, x14_10), (x14_7, x14_11),
             (x14_8, x14_12), (x14_9, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_8, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c728 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_6 x14_9
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
             (x14_5, x14_9), (x14_7, x14_11)])
          tree_14_5_opp_c723)
       (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c733 : CertTree 14 :=
  .branch x14_2 x14_7
    (.branch x14_3 x14_8
       tree_14_5_opp_c687
       tree_14_5_opp_c714)
    (.branch x14_5 x14_8
       (.branch x14_1 x14_6
          tree_14_5_opp_c728
          (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c741 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
          (x14_6, x14_10), (x14_8, x14_11)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c747 : CertTree 14 :=
  .branch x14_5 x14_8
    (.branch x14_2 x14_5
       (.branch x14_6 x14_10
          tree_14_5_opp_c741
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_6, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_8),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c749 : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_7 x14_12
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_9), (x14_7, x14_12)])
       tree_14_5_opp_c654)
    (.branch x14_3 x14_7
       (.branch x14_8 x14_10
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_9), (x14_8, x14_10)])
          tree_14_5_opp_c733)
       tree_14_5_opp_c747)

def tree_14_5_opp_c756 : CertTree 14 :=
  .branch x14_2 x14_8
    (.branch x14_6 x14_10
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_6, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_5), (x14_2, x14_8), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c758 : CertTree 14 :=
  .branch x14_8 x14_12
    (.branch x14_6 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
          (x14_6, x14_11), (x14_8, x14_12)])
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_7, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c598))
    (.branch x14_1 x14_5
       tree_14_5_opp_c749
       tree_14_5_opp_c756)

def tree_14_5_opp_c772 : CertTree 14 :=
  .branch x14_5 x14_11
    (.branch x14_1 x14_6
       (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
          (x14_5, x14_11), (x14_8, x14_12)])
       (.branch x14_2 x14_7
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_9),
             (x14_5, x14_11), (x14_8, x14_12)])
          (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c776 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_7),
       (x14_6, x14_10), (x14_8, x14_12)])
    (.branch x14_8 x14_11
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
             (x14_8, x14_11), (x14_9, x14_12)])
          tree_14_5_opp_c772)
       (.leaf true [(x14_1, x14_4), (x14_6, x14_9), (x14_7, x14_10),
          (x14_8, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c781 : CertTree 14 :=
  .branch x14_6 x14_9
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
       (x14_6, x14_9), (x14_8, x14_12)])
    (.branch x14_5 x14_8
       (.branch x14_2 x14_5
          tree_14_5_opp_c776
          (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c786 : CertTree 14 :=
  .branch x14_1 x14_4
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_5, x14_9), (x14_8, x14_12)])
    (.branch x14_3 x14_9
       (.branch x14_5 x14_7
          tree_14_5_opp_c781
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_3, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c799 : CertTree 14 :=
  .branch x14_1 x14_6
    (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_8),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_2 x14_7
       (.branch x14_2 x14_8
          (.leaf false [(x14_0, x14_1), (x14_2, x14_8), (x14_3, x14_9),
             (x14_5, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_6), (x14_2, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c804 : CertTree 14 :=
  .branch x14_5 x14_7
    (.branch x14_5 x14_8
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
             (x14_7, x14_11), (x14_9, x14_12)])
          tree_14_5_opp_c799)
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_8),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c808 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_1 x14_4
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_8),
          (x14_5, x14_9), (x14_7, x14_11)])
       (.branch x14_3 x14_9
          tree_14_5_opp_c804
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_3, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))

def tree_14_5_opp_c813 : CertTree 14 :=
  .branch x14_5 x14_10
    (.branch x14_7 x14_11
       (.branch x14_4 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_5, x14_9), (x14_7, x14_11)])
          tree_14_5_opp_c808)
       (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_5, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c814 : CertTree 14 :=
  .branch x14_8 x14_12
    (.branch x14_6 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
          (x14_6, x14_11), (x14_8, x14_12)])
       (.branch x14_7 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_9),
             (x14_7, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c786))
    tree_14_5_opp_c813

def tree_14_5_opp_c820 : CertTree 14 :=
  .branch x14_1 x14_5
    (.branch x14_3 x14_7
       (.branch x14_3 x14_8
          tree_14_5_opp_c814
          (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c821 : CertTree 14 :=
  .branch x14_2 x14_6
    (.branch x14_4 x14_8
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_5, x14_9), (x14_6, x14_11)])
          tree_14_5_opp_c576)
       tree_14_5_opp_c758)
    tree_14_5_opp_c820

def tree_14_5_opp_c832 : CertTree 14 :=
  .branch x14_9 x14_12
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
          (x14_6, x14_10), (x14_9, x14_12)])
       (.branch x14_2 x14_7
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_7), (x14_5, x14_8),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_7, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c837 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_9),
       (x14_7, x14_11), (x14_8, x14_12)])
    (.branch x14_2 x14_6
       (.branch x14_3 x14_6
          tree_14_5_opp_c832
          (.leaf true [(x14_2, x14_5), (x14_3, x14_6), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_5, x14_7),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c841 : CertTree 14 :=
  .branch x14_2 x14_5
    (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_7),
       (x14_6, x14_10), (x14_8, x14_12)])
    (.branch x14_6 x14_9
       (.branch x14_5 x14_7
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_7),
             (x14_6, x14_9), (x14_8, x14_12)])
          tree_14_5_opp_c837)
       (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c851 : CertTree 14 :=
  .branch x14_6 x14_9
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_9),
       (x14_7, x14_11), (x14_8, x14_12)])
    (.branch x14_2 x14_5
       (.branch x14_1 x14_6
          (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_8),
             (x14_5, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c855 : CertTree 14 :=
  .branch x14_1 x14_4
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_5, x14_10), (x14_8, x14_12)])
    (.branch x14_7 x14_11
       (.branch x14_4 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
             (x14_5, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c851)
       (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c865 : CertTree 14 :=
  .branch x14_1 x14_5
    (.branch x14_4 x14_7
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
             (x14_4, x14_7), (x14_8, x14_11)])
          (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_5, x14_10),
             (x14_8, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_4, x14_7), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c869 : CertTree 14 :=
  .branch x14_2 x14_5
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
       (x14_7, x14_11), (x14_8, x14_12)])
    (.branch x14_3 x14_6
       (.branch x14_2 x14_6
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_7, x14_11), (x14_8, x14_12)])
          tree_14_5_opp_c865)
       (.leaf true [(x14_2, x14_5), (x14_3, x14_6), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c879 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_2 x14_6
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_11)])
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_9),
             (x14_5, x14_11), (x14_8, x14_12)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_6), (x14_3, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_5, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c884 : CertTree 14 :=
  .branch x14_1 x14_6
    (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
       (x14_5, x14_11), (x14_8, x14_12)])
    (.branch x14_2 x14_7
       (.branch x14_2 x14_8
          tree_14_5_opp_c879
          (.leaf true [(x14_1, x14_6), (x14_2, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c888 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_5, x14_8),
       (x14_7, x14_11), (x14_9, x14_12)])
    (.branch x14_3 x14_6
       (.leaf false [(x14_0, x14_1), (x14_2, x14_5), (x14_3, x14_6),
          (x14_7, x14_11), (x14_8, x14_12)])
       (.branch x14_5 x14_11
          tree_14_5_opp_c884
          (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c893 : CertTree 14 :=
  .branch x14_1 x14_4
    tree_14_5_opp_c869
    (.branch x14_2 x14_5
       (.branch x14_5 x14_8
          tree_14_5_opp_c888
          (.leaf true [(x14_1, x14_4), (x14_5, x14_8), (x14_6, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_5), (x14_6, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c905 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
       (x14_4, x14_8), (x14_9, x14_13)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
          (x14_4, x14_8), (x14_9, x14_12)])
       (.branch x14_0 x14_4
          (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
             (x14_3, x14_7), (x14_8, x14_12)])
          (.leaf true [(x14_0, x14_4), (x14_5, x14_7), (x14_6, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c909 : CertTree 14 :=
  .branch x14_7 x14_9
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_7, x14_9), (x14_8, x14_12)])
    (.branch x14_4 x14_8
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_11)])
          tree_14_5_opp_c905)
       (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c913 : CertTree 14 :=
  .branch x14_6 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_6, x14_11), (x14_8, x14_12)])
    (.branch x14_2 x14_6
       (.branch x14_5 x14_7
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_7), (x14_8, x14_12)])
          tree_14_5_opp_c909)
       (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_5, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c918 : CertTree 14 :=
  .branch x14_7 x14_11
    (.branch x14_6 x14_9
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_9),
          (x14_7, x14_11), (x14_8, x14_12)])
       tree_14_5_opp_c893)
    (.branch x14_1 x14_5
       (.branch x14_1 x14_4
          tree_14_5_opp_c913
          (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_6, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c929 : CertTree 14 :=
  .branch x14_7 x14_9
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_7, x14_9), (x14_8, x14_12)])
    (.branch x14_6 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_6, x14_10), (x14_8, x14_12)])
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_7, x14_11), (x14_8, x14_12)])
          (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c933 : CertTree 14 :=
  .branch x14_2 x14_7
    (.branch x14_5 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_7), (x14_8, x14_12)])
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c929))
    (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c938 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_6 x14_10
       (.branch x14_1 x14_4
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_6, x14_10), (x14_8, x14_12)])
          tree_14_5_opp_c841)
       (.branch x14_5 x14_10
          tree_14_5_opp_c855
          tree_14_5_opp_c918))
    (.branch x14_1 x14_4
       (.branch x14_2 x14_6
          tree_14_5_opp_c933
          (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c945 : CertTree 14 :=
  .branch x14_5 x14_7
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_7), (x14_8, x14_12)])
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_10), (x14_8, x14_12)])
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
             (x14_6, x14_11), (x14_8, x14_12)])
          (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_5, x14_10),
             (x14_6, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c951 : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_2 x14_5
       (.branch x14_2 x14_6
          tree_14_5_opp_c945
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c965 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_10)])
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_7),
             (x14_4, x14_8), (x14_6, x14_11)])
          (.leaf true [(x14_4, x14_9), (x14_5, x14_10), (x14_6, x14_11),
             (x14_7, x14_12), (x14_8, x14_13)])))
    (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
       (x14_7, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c969 : CertTree 14 :=
  .branch x14_3 x14_6
    (.branch x14_8 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
          (x14_4, x14_7), (x14_8, x14_11)])
       (.branch x14_7 x14_12
          (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
             (x14_3, x14_8), (x14_7, x14_12)])
          tree_14_5_opp_c965))
    (.leaf true [(x14_3, x14_6), (x14_4, x14_9), (x14_5, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c972 : CertTree 14 :=
  .branch x14_8 x14_13
    (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
       (x14_4, x14_7), (x14_8, x14_13)])
    (.branch x14_9 x14_13
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
          (x14_4, x14_7), (x14_9, x14_13)])
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
             (x14_3, x14_8), (x14_5, x14_11)])
          tree_14_5_opp_c969))

def tree_14_5_opp_c977 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_7),
       (x14_3, x14_8), (x14_6, x14_10)])
    (.branch x14_1 x14_4
       (.branch x14_4 x14_7
          tree_14_5_opp_c972
          (.leaf true [(x14_4, x14_7), (x14_5, x14_9), (x14_6, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_6, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c987 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_5, x14_8), (x14_9, x14_13)])
    (.branch x14_6 x14_9
       (.branch x14_1 x14_4
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c991 : CertTree 14 :=
  .branch x14_7 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_8),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_5, x14_10), (x14_9, x14_12)])
       (.branch x14_5 x14_8
          tree_14_5_opp_c987
          (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_7, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c1003 : CertTree 14 :=
  .branch x14_2 x14_5
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_2 x14_8
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_8),
          (x14_6, x14_10), (x14_7, x14_11)])
       (.branch x14_8 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_6, x14_10), (x14_8, x14_11)])
          (.leaf true [(x14_0, x14_4), (x14_2, x14_5), (x14_8, x14_11),
             (x14_9, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c1011 : CertTree 14 :=
  .branch x14_4 x14_8
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_4, x14_8), (x14_5, x14_11)])
    (.branch x14_7 x14_12
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
          (x14_5, x14_11), (x14_7, x14_12)])
       (.branch x14_8 x14_13
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_11), (x14_8, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_9), (x14_5, x14_10),
             (x14_7, x14_12), (x14_8, x14_13)])))

def tree_14_5_opp_c1017 : CertTree 14 :=
  .branch x14_5 x14_11
    tree_14_5_opp_c1011
    (.branch x14_2 x14_8
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_1), (x14_2, x14_8), (x14_3, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_4), (x14_2, x14_8), (x14_5, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c1019 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
       (x14_4, x14_10), (x14_7, x14_11)])
    (.branch x14_1 x14_4
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_8), (x14_7, x14_11)])
          tree_14_5_opp_c1003)
       tree_14_5_opp_c1017)

def tree_14_5_opp_c1027 : CertTree 14 :=
  .branch x14_4 x14_8
    (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
       (x14_4, x14_8), (x14_5, x14_11)])
    (.branch x14_7 x14_12
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
          (x14_5, x14_11), (x14_7, x14_12)])
       (.branch x14_8 x14_13
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_11), (x14_8, x14_13)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_9), (x14_5, x14_10),
             (x14_7, x14_12), (x14_8, x14_13)])))

def tree_14_5_opp_c1032 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_1 x14_4
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
          (x14_6, x14_10), (x14_7, x14_11)])
       (.branch x14_5 x14_11
          tree_14_5_opp_c1027
          (.leaf true [(x14_1, x14_4), (x14_3, x14_6), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))
    (.leaf true [(x14_2, x14_5), (x14_3, x14_6), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1035 : CertTree 14 :=
  .branch x14_2 x14_9
    (.leaf false [(x14_0, x14_3), (x14_1, x14_8), (x14_2, x14_9),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
          (x14_6, x14_10), (x14_9, x14_12)])
       (.branch x14_3 x14_6
          tree_14_5_opp_c1019
          tree_14_5_opp_c1032))

def tree_14_5_opp_c1042 : CertTree 14 :=
  .branch x14_1 x14_4
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_8), (x14_7, x14_11)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_7, x14_11), (x14_9, x14_12)])
          (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
             (x14_9, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_6, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1053 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
       (x14_4, x14_10), (x14_9, x14_12)])
    (.branch x14_5 x14_11
       (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
          (x14_5, x14_11), (x14_9, x14_12)])
       (.branch x14_6 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_6, x14_10), (x14_9, x14_12)])
          (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c1057 : CertTree 14 :=
  .branch x14_9 x14_12
    (.branch x14_5 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_7), (x14_9, x14_12)])
       (.branch x14_4 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
             (x14_4, x14_8), (x14_9, x14_12)])
          tree_14_5_opp_c1053))
    (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_7, x14_11),
       (x14_9, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1062 : CertTree 14 :=
  .branch x14_6 x14_9
    (.branch x14_1 x14_4
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_8), (x14_6, x14_9)])
          tree_14_5_opp_c1057)
       (.leaf true [(x14_1, x14_4), (x14_5, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_0, x14_4), (x14_6, x14_9), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1064 : CertTree 14 :=
  .branch x14_5 x14_10
    (.branch x14_4 x14_8
       (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_10)])
       tree_14_5_opp_c991)
    (.branch x14_7 x14_11
       (.branch x14_6 x14_10
          tree_14_5_opp_c1035
          tree_14_5_opp_c1042)
       tree_14_5_opp_c1062)

def tree_14_5_opp_c1086 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
       (x14_6, x14_10), (x14_8, x14_11)])
    (.branch x14_0 x14_4
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
             (x14_3, x14_9), (x14_7, x14_11)])
          (.leaf true [(x14_2, x14_8), (x14_3, x14_9), (x14_4, x14_10),
             (x14_5, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_2, x14_5), (x14_8, x14_11),
          (x14_9, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c1095 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_6, x14_11),
       (x14_7, x14_12), (x14_9, x14_13)])
    (.branch x14_2 x14_8
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_8),
          (x14_6, x14_11), (x14_7, x14_12)])
       (.branch x14_3 x14_9
          (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
             (x14_3, x14_9), (x14_7, x14_11)])
          (.leaf true [(x14_2, x14_8), (x14_3, x14_9), (x14_4, x14_10),
             (x14_5, x14_11), (x14_12, x14_13)])))

def tree_14_5_opp_c1100 : CertTree 14 :=
  .branch x14_6 x14_10
    (.branch x14_2 x14_5
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
          (x14_6, x14_10), (x14_7, x14_11)])
       (.branch x14_2 x14_8
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_8),
             (x14_6, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c1086))
    (.branch x14_0 x14_4
       (.branch x14_7 x14_12
          tree_14_5_opp_c1095
          (.leaf true [(x14_4, x14_8), (x14_5, x14_9), (x14_6, x14_10),
             (x14_7, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1105 : CertTree 14 :=
  .branch x14_6 x14_11
    (.branch x14_3 x14_6
       (.branch x14_4 x14_10
          (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
             (x14_4, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c1100)
       (.leaf true [(x14_3, x14_6), (x14_4, x14_9), (x14_5, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
       (x14_6, x14_11), (x14_12, x14_13)])

def tree_14_5_opp_c1109 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_7, x14_11), (x14_9, x14_12)])
    (.branch x14_6 x14_12
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_7),
             (x14_5, x14_11), (x14_6, x14_12)])
          tree_14_5_opp_c1105)
       (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
          (x14_6, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1119 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_10), (x14_9, x14_12)])
    (.branch x14_7 x14_12
       (.branch x14_6 x14_10
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_5),
             (x14_6, x14_10), (x14_7, x14_12)])
          (.leaf true [(x14_3, x14_8), (x14_5, x14_9), (x14_6, x14_10),
             (x14_7, x14_11), (x14_12, x14_13)]))
       (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_6, x14_11),
          (x14_7, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c1124 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_5 x14_10
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_7),
             (x14_5, x14_10), (x14_6, x14_11)])
          tree_14_5_opp_c1119)
       (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
          (x14_7, x14_11), (x14_12, x14_13)]))
    (.leaf true [(x14_2, x14_5), (x14_4, x14_9), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1125 : CertTree 14 :=
  .branch x14_7 x14_11
    (.branch x14_5 x14_8
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
          (x14_5, x14_8), (x14_7, x14_11)])
       (.branch x14_5 x14_10
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c1109))
    tree_14_5_opp_c1124

def tree_14_5_opp_c1126 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_10)])
       (.branch x14_6 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_7),
             (x14_4, x14_8), (x14_6, x14_11)])
          (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
             (x14_6, x14_11), (x14_12, x14_13)])))
    tree_14_5_opp_c1125

def tree_14_5_opp_c1129 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_0 x14_4
       tree_14_5_opp_c977
       (.branch x14_1 x14_8
          tree_14_5_opp_c1064
          (.leaf true [(x14_0, x14_4), (x14_1, x14_8), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.branch x14_1 x14_4
       tree_14_5_opp_c1126
       (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1144 : CertTree 14 :=
  .branch x14_8 x14_11
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
       (x14_4, x14_7), (x14_8, x14_11)])
    (.branch x14_8 x14_13
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
          (x14_4, x14_7), (x14_8, x14_13)])
       (.branch x14_7 x14_12
          (.leaf false [(x14_0, x14_4), (x14_1, x14_5), (x14_2, x14_6),
             (x14_3, x14_8), (x14_7, x14_12)])
          (.leaf true [(x14_4, x14_9), (x14_5, x14_10), (x14_6, x14_11),
             (x14_7, x14_12), (x14_8, x14_13)])))

def tree_14_5_opp_c1149 : CertTree 14 :=
  .branch x14_6 x14_10
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_8),
       (x14_6, x14_10), (x14_7, x14_11)])
    (.branch x14_0 x14_4
       (.branch x14_4 x14_7
          tree_14_5_opp_c1144
          (.leaf true [(x14_4, x14_7), (x14_5, x14_9), (x14_6, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_5, x14_8), (x14_6, x14_10),
          (x14_9, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1153 : CertTree 14 :=
  .branch x14_4 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_6),
       (x14_4, x14_10), (x14_7, x14_11)])
    (.branch x14_1 x14_4
       (.branch x14_5 x14_8
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_8), (x14_7, x14_11)])
          tree_14_5_opp_c1149)
       (.leaf true [(x14_1, x14_4), (x14_5, x14_10), (x14_6, x14_11),
          (x14_8, x14_12), (x14_9, x14_13)]))

def tree_14_5_opp_c1158 : CertTree 14 :=
  .branch x14_5 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_3 x14_8
       (.branch x14_3 x14_6
          tree_14_5_opp_c1153
          (.leaf true [(x14_3, x14_6), (x14_4, x14_9), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_3, x14_8), (x14_4, x14_9), (x14_5, x14_10),
          (x14_6, x14_11), (x14_12, x14_13)]))

def tree_14_5_opp_c1162 : CertTree 14 :=
  .branch x14_9 x14_13
    (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_6),
       (x14_4, x14_8), (x14_9, x14_13)])
    (.branch x14_9 x14_12
       (.leaf false [(x14_0, x14_2), (x14_1, x14_5), (x14_3, x14_7),
          (x14_4, x14_8), (x14_9, x14_12)])
       (.branch x14_7 x14_11
          tree_14_5_opp_c1158
          (.leaf true [(x14_1, x14_6), (x14_5, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))

def tree_14_5_opp_c1166 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_6 x14_11
       (.leaf false [(x14_0, x14_3), (x14_1, x14_5), (x14_2, x14_7),
          (x14_4, x14_8), (x14_6, x14_11)])
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_11)])
          tree_14_5_opp_c1162))
    (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_5, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1183 : CertTree 14 :=
  .branch x14_0 x14_4
    (.leaf false [(x14_0, x14_4), (x14_1, x14_6), (x14_2, x14_7),
       (x14_3, x14_8), (x14_5, x14_11)])
    (.branch x14_1 x14_8
       (.branch x14_2 x14_9
          (.leaf false [(x14_0, x14_3), (x14_1, x14_8), (x14_2, x14_9),
             (x14_6, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_4), (x14_2, x14_9), (x14_5, x14_10),
             (x14_7, x14_12), (x14_8, x14_13)]))
       (.leaf true [(x14_0, x14_4), (x14_1, x14_8), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1186 : CertTree 14 :=
  .branch x14_5 x14_10
    (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_8),
       (x14_5, x14_10), (x14_7, x14_11)])
    (.branch x14_7 x14_12
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_8),
          (x14_5, x14_11), (x14_7, x14_12)])
       (.branch x14_8 x14_13
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_5, x14_11), (x14_8, x14_13)])
          tree_14_5_opp_c1183))

def tree_14_5_opp_c1191 : CertTree 14 :=
  .branch x14_5 x14_11
    (.branch x14_4 x14_8
       (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_11)])
       (.branch x14_1 x14_6
          tree_14_5_opp_c1186
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_9), (x14_5, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1195 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_3 x14_9
       (.leaf false [(x14_0, x14_1), (x14_2, x14_8), (x14_3, x14_9),
          (x14_6, x14_10), (x14_7, x14_11)])
       (.branch x14_9 x14_12
          (.leaf false [(x14_0, x14_1), (x14_2, x14_7), (x14_3, x14_8),
             (x14_6, x14_10), (x14_9, x14_12)])
          tree_14_5_opp_c1191))
    (.leaf true [(x14_1, x14_4), (x14_3, x14_8), (x14_5, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1200 : CertTree 14 :=
  .branch x14_6 x14_10
    (.branch x14_7 x14_11
       (.branch x14_1 x14_4
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_8),
             (x14_6, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c1195)
       (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))
    (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_6, x14_10),
       (x14_8, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1203 : CertTree 14 :=
  .branch x14_1 x14_5
    (.branch x14_1 x14_6
       tree_14_5_opp_c1129
       (.branch x14_2 x14_8
          tree_14_5_opp_c1166
          (.leaf true [(x14_1, x14_6), (x14_2, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.branch x14_2 x14_8
       tree_14_5_opp_c1200
       (.leaf true [(x14_1, x14_5), (x14_2, x14_8), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1210 : CertTree 14 :=
  .branch x14_4 x14_8
    (.branch x14_5 x14_10
       (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_7),
          (x14_4, x14_8), (x14_5, x14_10)])
       (.branch x14_5 x14_11
          (.leaf false [(x14_0, x14_1), (x14_2, x14_6), (x14_3, x14_7),
             (x14_4, x14_8), (x14_5, x14_11)])
          (.leaf true [(x14_2, x14_7), (x14_4, x14_9), (x14_5, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)])))
    (.leaf true [(x14_2, x14_7), (x14_4, x14_8), (x14_5, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1215 : CertTree 14 :=
  .branch x14_2 x14_7
    tree_14_5_opp_c1203
    (.branch x14_1 x14_6
       (.branch x14_3 x14_8
          tree_14_5_opp_c1210
          (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_6), (x14_2, x14_7), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1224 : CertTree 14 :=
  .branch x14_6 x14_11
    (.branch x14_2 x14_7
       (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_7),
          (x14_5, x14_10), (x14_6, x14_11)])
       (.branch x14_3 x14_8
          (.leaf false [(x14_0, x14_2), (x14_1, x14_4), (x14_3, x14_8),
             (x14_5, x14_10), (x14_6, x14_11)])
          (.leaf true [(x14_2, x14_7), (x14_3, x14_8), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_6, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1229 : CertTree 14 :=
  .branch x14_9 x14_12
    (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
       (x14_5, x14_10), (x14_9, x14_12)])
    (.branch x14_1 x14_5
       (.branch x14_1 x14_6
          tree_14_5_opp_c1224
          (.leaf true [(x14_1, x14_6), (x14_5, x14_9), (x14_7, x14_11),
             (x14_8, x14_12), (x14_10, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_4, x14_9), (x14_7, x14_11),
          (x14_8, x14_12), (x14_10, x14_13)]))

def tree_14_5_opp_c1234 : CertTree 14 :=
  .branch x14_2 x14_5
    (.branch x14_5 x14_10
       (.branch x14_7 x14_11
          (.leaf false [(x14_0, x14_3), (x14_1, x14_4), (x14_2, x14_6),
             (x14_5, x14_10), (x14_7, x14_11)])
          tree_14_5_opp_c1229)
       (.leaf true [(x14_3, x14_7), (x14_4, x14_9), (x14_5, x14_10),
          (x14_8, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_2, x14_5), (x14_3, x14_7), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1244 : CertTree 14 :=
  .branch x14_7 x14_11
    (.branch x14_4 x14_8
       (.leaf false [(x14_0, x14_2), (x14_1, x14_3), (x14_4, x14_8),
          (x14_5, x14_10), (x14_7, x14_11)])
       (.branch x14_1 x14_6
          (.leaf false [(x14_0, x14_2), (x14_1, x14_6), (x14_3, x14_8),
             (x14_5, x14_10), (x14_7, x14_11)])
          (.leaf true [(x14_1, x14_6), (x14_4, x14_8), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_7, x14_11),
       (x14_8, x14_12), (x14_10, x14_13)])

def tree_14_5_opp_c1250 : CertTree 14 :=
  .branch x14_3 x14_8
    (.branch x14_4 x14_7
       (.branch x14_5 x14_10
          tree_14_5_opp_c1244
          (.leaf true [(x14_2, x14_6), (x14_4, x14_9), (x14_5, x14_10),
             (x14_8, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_2, x14_6), (x14_4, x14_7), (x14_5, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))
    (.leaf true [(x14_2, x14_6), (x14_3, x14_8), (x14_4, x14_9),
       (x14_10, x14_12), (x14_11, x14_13)])

def tree_14_5_opp_c1255 : CertTree 14 :=
  .branch x14_2 x14_6
    (.branch x14_3 x14_7
       tree_14_5_opp_c1215
       (.branch x14_1 x14_4
          tree_14_5_opp_c1234
          (.leaf true [(x14_1, x14_4), (x14_3, x14_7), (x14_5, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)])))
    (.branch x14_1 x14_5
       (.branch x14_3 x14_7
          tree_14_5_opp_c1250
          (.leaf true [(x14_2, x14_6), (x14_3, x14_7), (x14_4, x14_9),
             (x14_10, x14_12), (x14_11, x14_13)]))
       (.leaf true [(x14_1, x14_5), (x14_2, x14_6), (x14_4, x14_9),
          (x14_10, x14_12), (x14_11, x14_13)]))

def tree_14_5_opp_c1257 : CertTree 14 :=
  .branch x14_5 x14_9
    tree_14_5_opp_c821
    (.branch x14_8 x14_12
       (.branch x14_3 x14_7
          tree_14_5_opp_c938
          tree_14_5_opp_c951)
       tree_14_5_opp_c1255)

def tree_14_5_opp : CertTree 14 :=
  .branch x14_4 x14_9
    tree_14_5_opp_c550
    tree_14_5_opp_c1257

theorem tree_14_5_opp_ok :
    verifyCertTree 5 5 tree_14_5_opp fixedF_14_5_opp fixedT_14_5_opp = true := by
  decide

end Arxiv.«2511.02892»
