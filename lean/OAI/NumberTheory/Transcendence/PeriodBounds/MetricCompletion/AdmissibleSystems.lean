module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PaddedApproximation
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric

/-!
# Admitted gallery as market

LatticeAction and CAT structure for points approximable after allowed
padding. All calls etc. are those in the complete ambient system.
Some subtype constructions adapted in particular from
OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Gallery

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {R : Type 1} [GateSystem R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)]
  [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable {A B C : R}
variable {G : Gallery X} {S : Mask R} {P : StillBase X}

lemma Admits.shift {x : G.Y A} (hx : G.Admits S P x) (s : ℝ) :
    G.Admits S P (shift x s) := by
  intro ε hε
  obtain ⟨B,b,y,d⟩ := hx hε
  exact ⟨B,b,Ledger.shift y s, by rwa [send_shift, LatticeAction.shift_pack, dist_shift]⟩

lemma Admits.sup {x y : G.Y A} (hx : G.Admits S P x) (hy : G.Admits S P y) :
    G.Admits S P (x ⊔ y) := by
  intro ε hε
  obtain ⟨B,b,u,v,d,e⟩ := approx_two hx hy (half_pos hε)
  refine ⟨B,b,u ⊔ v,?_⟩
  rw [send_sup, LatticeAction.sup_pack]
  exact (dist_sup_le ..).trans_lt ((add_lt_add d e).trans_eq (add_halves ε))

lemma Admits.inf {x y : G.Y A} (hx : G.Admits S P x) (hy : G.Admits S P y) :
    G.Admits S P (x ⊓ y) := by
  intro ε hε
  obtain ⟨B,b,u,v,d,e⟩ := approx_two hx hy (half_pos hε)
  refine ⟨B,b,u ⊓ v,?_⟩
  rw [send_inf, LatticeAction.inf_pack]
  exact (dist_inf_le ..).trans_lt ((add_lt_add d e).trans_eq (add_halves ε))

lemma geoconvex_admits [∀ A, Space (X A)] (G : Gallery X) (S : Mask R)
    (P : StillBase X) (A : R) : Geoconvex {x : G.Y A | G.Admits S P x} := by
  intro x hx y hy t ε hε
  obtain ⟨B,b,u,v,d,e⟩ := approx_two hx hy (half_pos hε)
  refine ⟨B,b,chord u v t,?_⟩
  rw [G.isometry_send.map_chord, pack_chord_right]
  apply (dist_chord_le ..).trans_lt
  calc
    _ ≤ (1 - (t:ℝ)) * (ε/2) + (t:ℝ) * (ε/2) :=
      add_le_add (mul_le_mul_of_nonneg_left d.le (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left e.le t.2.1)
    _ < ε := by linarith

instance [∀ A, Space (X A)] : Space (G.Slot S P A) :=
  (G.geoconvex_admits S P A).space

instance : Lattice (G.Slot S P A) := by
  letI : LE (G.Slot S P A) := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT (G.Slot S P A) := ⟨fun x y => x.val < y.val⟩
  letI : Max (G.Slot S P A) :=
    ⟨fun x y => ⟨x.val ⊔ y.val, Admits.sup x.property y.property⟩⟩
  letI : Min (G.Slot S P A) :=
    ⟨fun x y => ⟨x.val ⊓ y.val, Admits.inf x.property y.property⟩⟩
  have hf : Function.Injective (fun x : G.Slot S P A => x.val) :=
    fun _ _ => Subtype.ext
  exact hf.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Book (G.Slot S P A) where
  vol x := vol x.val
  vol_strictMono _ _ h := vol_strictMono h
  vol_sup_add_vol_inf x y := vol_sup_add_vol_inf x.val y.val
  shift x s := ⟨shift x.val s, Admits.shift x.property s⟩
  shift_zero _ := Subtype.ext (shift_zero _)
  shift_shift _ _ _ := Subtype.ext (shift_shift ..)
  shift_mono_left s x y h := shift_mono_left s (show x.val ≤ y.val from h)
  shift_mono_right x _ _ h := shift_mono_right x.val h
  vol_shift_sub x y s := vol_shift_sub x.val y.val s
  vol_shift x s := vol_shift x.val s

instance : Priced (G.Slot S P A) where
  integrable_call x y := integrable_call x.val y.val
  dist_sq x y := Priced.dist_sq x.val y.val

instance : LatticeAction (G.Slot S P) where
  vol_run g x := LatticeAction.vol_run g x.val
  run_sup g x y := Subtype.ext (LatticeAction.run_sup g x.val y.val)
  run_inf g x y := Subtype.ext (LatticeAction.run_inf g x.val y.val)
  run_shift g x s := Subtype.ext (LatticeAction.run_shift g x.val s)
  vol_pack x y := LatticeAction.vol_pack x.val y.val
  sup_pack x y z := Subtype.ext (LatticeAction.sup_pack x.val y.val z.val)
  inf_pack x y z := Subtype.ext (LatticeAction.inf_pack x.val y.val z.val)
  shift_pack x s z := Subtype.ext (LatticeAction.shift_pack x.val s z.val)

variable (G S P)

@[simp] lemma dist_put (x y : X A) : dist (G.put S P x) (G.put S P y) = dist x y :=
  G.dist_send x y

lemma isometry_put : Isometry (G.put S P (A := A)) :=
  Isometry.of_dist_eq <| G.dist_put S P

@[simp] lemma put_run (g : A ⇝ B) (x : X A) :
    G.put S P (run g x) = run g (G.put S P x) :=
  (G.inclusion S P).send_run ..

@[simp] lemma put_pack (x : X A) (y : X B) :
    G.put S P (x ⊠ y) = G.put S P x ⊠ G.put S P y :=
  (G.inclusion S P).send_pack ..

@[simp] lemma put_vac : G.put S P vac = vac :=
  (G.inclusion S P).send_vac

@[simp] lemma vol_put (x : X A) : vol (G.put S P x) = vol x :=
  G.vol_send x

@[simp] lemma put_shift (x : X A) (s : ℝ) :
    G.put S P (shift x s) = shift (G.put S P x) s :=
  Subtype.ext (G.send_shift x s)

@[simp] lemma put_sup (x y : X A) :
    G.put S P (x ⊔ y) = G.put S P x ⊔ G.put S P y :=
  Subtype.ext (G.send_sup x y)

@[simp] lemma put_inf (x y : X A) :
    G.put S P (x ⊓ y) = G.put S P x ⊓ G.put S P y :=
  Subtype.ext (G.send_inf x y)

@[simp] lemma gap_put (x y : X A) :
    gap (G.put S P x) (G.put S P y) = gap x y := by
  rw [gap, ← put_sup, vol_put, vol_put]
  rfl

@[simp] lemma call_put (x y : X A) :
    call (G.put S P x) (G.put S P y) = call x y := by
  funext
  rw [call, ← put_shift, gap_put]
  rfl

@[simp] lemma balanced_put (x y : X A) :
    Balanced (G.put S P x) (G.put S P y) ↔ Balanced x y := by
  unfold OAI.NumberTheory.Transcendence.Schanuel.Circuit.Balanced
  rw [← put_pack, ← put_pack, dist_put, dist_put]

instance [Anchor X] : Anchor (G.Slot S P) where
  basePt A := G.put S P (basePt A)
  base_unit := by rw [Anchor.base_unit, put_vac]
  base_pair A B := by rw [Anchor.base_pair, put_pack]
  run_balanced g := by rw [← put_run, balanced_put]; exact Anchor.run_balanced g

instance : Nonempty (G.Slot S P A) :=
  ⟨G.put S P (P.o A)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Gallery
