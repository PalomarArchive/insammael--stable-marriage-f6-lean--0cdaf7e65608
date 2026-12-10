# PORT_DIFF: v01 (Lean 4.27.0, Mathlib a3a10db0) -> v02 (Lean 4.36.0, Mathlib fc4f59e5, `module`)

Baseline for the comparison = the purely mechanical conversion (`scripts/to_module.py`: `module`, `public import`, `@[expose] public section`).
Only lines beyond that conversion are listed as "changes". SHA-256 are of the full files.

## Lean/F6Package.lean
- v01 SHA-256 `422d7b5945e8fd35f5db0571402e2440d8f85150f4a26a20458d015345b86de1`
- v02 SHA-256 `d14fe6f1938a7edfa7ef4bdf4e5fa90af7e82854b14ee2ed0501481fb52ec542`
- lines changed beyond mechanical `module` conversion: 1
```diff
--- mechanical
+++ v02
@@ -7,0 +8 @@
+public import F6Package.LowerBoundDS3
```

## Lean/Audit/ReviewerCheck.lean
- v01 SHA-256 `49725b5508c98ff23b0c8a266e0873661caed66715ef19348cfee37bda8368e5`
- v02 SHA-256 `ce297be92c22bbb2c737df4d6a0312b4f34700eda43a0e23e97246177b9b392b`
- lines changed beyond mechanical `module` conversion: 7
```diff
--- mechanical
+++ v02
@@ -11,0 +12 @@
+public import F6Package.LowerBoundDS3
@@ -74,0 +76,6 @@
+
+-- v02 additions: unconditional lower bound (paper S8, DS_3), kernel `decide`, no `native_decide`
+#check @F6Package.LowerBound.ds3_raw
+#print axioms F6Package.LowerBound.ds3_raw
+#print axioms F6Package.LowerBound.stab_stable
+#print axioms F6Package.LowerBound.stab_inj
```

## Lean/F6Package/Compose.lean
- v01 SHA-256 `ccb0c716a0b37199b7cefcda3b666621063d60c84d30041ac018a69bb9cb1537`
- v02 SHA-256 `222e39d9aec773e0b28f0afe8d49287142fc0cbee9bad542f70bc190a3ac1909`
- lines changed beyond mechanical `module` conversion: 0

## Lean/F6Package/Execution.lean
- v01 SHA-256 `f08be71367b1f0b401866d3a7007ca1d27b5aa264cdad7b62094495d119b6681`
- v02 SHA-256 `d9d593afeb1991efbff41a3f545c3f320b7feef9a30e1bafac5ed59a3b5dfbe5`
- lines changed beyond mechanical `module` conversion: 0

## Lean/F6Package/Forbidden.lean
- v01 SHA-256 `7d250a16be327634329df6a4384033ea90f649a5fa33182a107ca65bfeb0efe4`
- v02 SHA-256 `6126fc8b63cd0c7a9c1b6c351f39b837407522aba0053f200f51e17f9c1321bf`
- lines changed beyond mechanical `module` conversion: 0

## Lean/F6Package/General.lean
- v01 SHA-256 `6846499c58d644b248139f648d69c598391a16d3efa045654f50e4b8e13eb671`
- v02 SHA-256 `ba10e514857615c20f5a08dd4dcc177873598dece4592e50be0e58c7ce6da2e0`
- lines changed beyond mechanical `module` conversion: 0

## Lean/F6Package/Layered.lean
- v01 SHA-256 `1afc604c77e8cc7909c3a9d94a87b8369ff7c9335d0e88ff0aecfca8caebf136`
- v02 SHA-256 `227c2bbd57b53651632a627de50ddf0878ce44a2fe31466f82f026a912b308da`
- lines changed beyond mechanical `module` conversion: 51
```diff
--- mechanical
+++ v02
@@ -81,2 +80,0 @@
-  obtain ⟨i, a⟩ := p
-  obtain ⟨j, b⟩ := q
@@ -209,0 +208,8 @@
+/-- Lower element `(i,a)` of the cross pair. -/
+def crossL (L : ℕ) (p : Fin (L - 1) × Fin 3) : Layered L :=
+  ((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin L), p.2)
+
+/-- Upper element `(i+1,a)` of the cross pair. -/
+def crossR (L : ℕ) (p : Fin (L - 1) × Fin 3) : Layered L :=
+  ((⟨p.1.val + 1, by have := p.1.isLt; omega⟩ : Fin L), p.2)
+
@@ -212,2 +218,6 @@
-  {((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin L), p.2),
-   ((⟨p.1.val + 1, by have := p.1.isLt; omega⟩ : Fin L), p.2)}
+  {crossL L p, crossR L p}
+
+theorem mem_cross {L : ℕ} {p : Fin (L - 1) × Fin 3} {u : Layered L} :
+    u ∈ cross L p ↔ u = crossL L p ∨ u = crossR L p := by
+  unfold cross
+  exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)
@@ -219 +229 @@
-  simp only [cross, Finset.mem_insert, Finset.mem_singleton] at hu hv
+  rw [mem_cross] at hu hv
@@ -223 +233 @@
-    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at h; omega
+    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [crossL, crossR] at h; omega
@@ -250,3 +260,2 @@
-        simp only [cross]
-        have e1 : ((⟨x.1.val, by omega⟩ : Fin L), x.2) = x := rfl
-        have e2 : ((⟨x.1.val + 1, by omega⟩ : Fin L), x.2) = y :=
+        have e1 : crossL L (⟨x.1.val, by omega⟩, x.2) = x := rfl
+        have e2 : crossR L (⟨x.1.val, by omega⟩, x.2) = y :=
@@ -253,0 +263 @@
+        unfold cross
@@ -280,5 +290,5 @@
-  have h1 : ((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin L), p.2) ∈ cross L q := by
-    rw [← h]; simp [cross]
-  have h2 : ((⟨p.1.val + 1, by have := p.1.isLt; omega⟩ : Fin L), p.2) ∈ cross L q := by
-    rw [← h]; simp [cross]
-  simp only [cross, Finset.mem_insert, Finset.mem_singleton] at h1 h2
+  have h1 : crossL L p ∈ cross L q := by
+    rw [← h]; exact mem_cross.mpr (Or.inl rfl)
+  have h2 : crossR L p ∈ cross L q := by
+    rw [← h]; exact mem_cross.mpr (Or.inr rfl)
+  rw [mem_cross] at h1 h2
@@ -289 +299,2 @@
-      simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 <;> omega
+      (have e1 := eq_iff.mp h1; have e2 := eq_iff.mp h2
+       simp only [crossL, crossR] at e1 e2; omega)
@@ -302,4 +313,2 @@
-  have m1 : ((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin L), p.2) ∈ cross L p := by
-    simp [cross]
-  have m2 : ((⟨p.1.val + 1, by have := p.1.isLt; omega⟩ : Fin L), p.2) ∈ cross L p := by
-    simp [cross]
+  have m1 : crossL L p ∈ cross L p := mem_cross.mpr (Or.inl rfl)
+  have m2 : crossR L p ∈ cross L p := mem_cross.mpr (Or.inr rfl)
@@ -308,2 +317,2 @@
-  have := congrArg Fin.val (a1.trans a2.symm)
-  simp at this
+  have : p.1.val = p.1.val + 1 := congrArg Fin.val (a1.trans a2.symm)
+  omega
```

## Lean/StableMarriageF6/DilworthTheorem.lean
- v01 SHA-256 `bfbd7c9505c0bdc4d8ba7ff49b3a1b39243ee35f3ad21d87a287a3df3a48faea`
- v02 SHA-256 `6b33787ecd2da3738d23a69f07ec4ddf4cedbdc81631f04bcc07f02c676fd29d`
- lines changed beyond mechanical `module` conversion: 0

## Lean/StableMarriageF6/F6ConvexWindow.lean
- v01 SHA-256 `9d42363cf44c10b790a2cd08a1fc3589b608ed614720e7ff54d1e7dfb13034a6`
- v02 SHA-256 `d57946bd625e8f26c6555547989e022c5ed51b2101cd1aba8c962a2257cc9f53`
- lines changed beyond mechanical `module` conversion: 6
```diff
--- mechanical
+++ v02
@@ -655 +655,5 @@
-      simpa only [sum_boole] using congrArg Finset.card hsets
+      have hcard :
+          ((d.part i).filter (fun x => x ∈ T)).card =
+            (T.filter (fun x => d.color x = i)).card :=
+        congrArg Finset.card hsets
+      simpa only [sum_boole, Nat.cast_id] using hcard
```

## Lean/StableMarriageF6/F6ConvexWindowFull.lean
- v01 SHA-256 `f71193179bee522d5f43060260f1974bc6bfcbb0ead43e759858fa939e7fe189`
- v02 SHA-256 `3590914c3c87e44d7d22b27f0510968a09b7191e7278f0536fd13d2da442bdba`
- lines changed beyond mechanical `module` conversion: 0

## Lean/StableMarriageF6/F6ConvexWindowN15.lean
- v01 SHA-256 `4736ca2c9621786db46d392e36ed0d512110c5fa21d3e21ab81498cfe78c46d6`
- v02 SHA-256 `640fa2b9b46e7daf86c99728b50b48756dfff698407b8f30af6d0abd23ae5745`
- lines changed beyond mechanical `module` conversion: 0

## Lean/StableMarriageF6/F6RotationSupportCI2.lean
- v01 SHA-256 `fb4d3c7ac3a73c07e2058459b5c80e6d60896ff067c2f5912fef50521dcaca4a`
- v02 SHA-256 `825d05c98e0a52e581be88f6b5d9b18cd6f127f051c4bd231f9c71753f3af1d7`
- lines changed beyond mechanical `module` conversion: 0

## Lean/StableMarriageF6/F6SmallBlockTokenCapacity.lean
- v01 SHA-256 `b46f9794030eecdef2bb4609968fd37dcc3a62cc68f6b1e64ad2418722e38d11`
- v02 SHA-256 `9dd0d3e57626765c3254598e478a43997e43064f5e7f227b7b1b529720760a83`
- lines changed beyond mechanical `module` conversion: 0

## Reasons for the non-mechanical changes (Lean 4.36.0 / Mathlib fc4f59e5)
1. `Lean/StableMarriageF6/F6ConvexWindow.lean` (6 lines): the compatibility patch already used in the earlier public release (v08, `verification/LEAN_COMPATIBILITY_DIFF.txt` of that release). Error: `Type mismatch: After simplification, term congrArg card hsets has type ... but is expected ↑(...)` at the `simpa only [sum_boole] using congrArg Finset.card hsets` step; fix: an explicit `have hcard` and `Nat.cast_id` in the simp set. No statement changed.
2. `Lean/F6Package/Layered.lean` (51 changed lines): `simp` lemmas about `Finset` membership no longer fire on terms whose elements are written as `Prod` values while the ambient type is the semireducible `def Layered L := Fin L × Fin 3` (`Finset.mem_insert`, `Prod.ext_iff`, `le_def` reported as unused simp arguments; `omega` then saw un-unfolded goals; `cases` on an unfolded list membership failed). Fix, purely proof-internal: new auxiliary definitions `crossL`, `crossR` (elements typed `Layered L`) and lemma `mem_cross`, plus replacing five `simp` calls by `rw`/`exact`/`omega` steps. `cross`, `F2`, `antichains_eq`, `card_F1`, `card_F2`, `layered_*` keep exactly the same statements (see `verification/STATEMENT_DIFF_v01_v02.txt`).
3. `Lean/F6Package.lean`, `Lean/Audit/ReviewerCheck.lean`: one new import (`F6Package.LowerBoundDS3`) and, in ReviewerCheck, four appended lines for the new lower-bound declarations.
4. New files `Lean/F6Package/LowerBoundDS3.lean` (generated by `scripts/gen_lowerbound_lean.py`), `Challenge.lean`, `Solution.lean`.
5. The five other F6Package files and the five other frozen files: only the mechanical `module` conversion; all compile unchanged.

## Stage 2 (v03) additions
New files, no changes to the files listed above: `Lean/F6Package/Matching/{Statement,Decomposition,Lattice,Birkhoff,Irreducible,Execution,Main}.lean`;
`Lean/F6Package.lean` and `Lean/Audit/ReviewerCheck.lean` gain imports/`#print axioms` lines for them.
