module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Line
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Panel

/-!
# Dynamic row ports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray

section

variable {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι]
  {j : ι} (v : ι → S)

lemma dot_shift (h : v j = 1) (x) (a) :
    v ⬝ᵥ (x + Pi.single j a) = v ⬝ᵥ x + a := by
  rw [dotProduct_add, dotProduct_single, h, one_mul]

end

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R]
  [Fintype ι] [DecidableEq ι] {j : ι}

namespace Bank

variable (b : Bank R ι)

/-- Dynamic reading with pivot j. -/
def scan (v : ι → b.g.S) (h : v j = 1) (u : b.Y → b.g.S) :
    Port b.g.Solo b.Label where
  get x := v ⬝ᵥ x.2 + u x.1
  put x y := (x.1, x.2 + Pi.single j (y - (v ⬝ᵥ x.2 + u x.1)))
  get_put x y := by dsimp; rw [dot_shift v h]; abel
  put_get x := by simp
  put_put x y z := by
    dsimp
    rw [dot_shift v h, add_assoc x.2, ← Pi.single_add]
    congr 3
    abel

end Bank

variable {b : Rig U R ι}

namespace Rig

omit [DecidableEq ι] in
lemma Pick.same_move (p : b.Pick) (g) (i s x y) :
    (p.move g).Same i s x y ↔
      p.Same i s (x.1, g i x.2) (y.1, g i y.2) := Iff.rfl

omit [DecidableEq ι] in
lemma Pick.orbit_move (p : b.Pick) (g) (i s x y) :
    (p.move g).Orbit i s x y ↔
      p.Orbit i s (x.1, g i x.2) (y.1, g i y.2) := by
  let e := (b i).substGate (g i)
  exact e.toEquiv.eq_symm_apply.symm

namespace Line

variable (v : b.Line j) (u : b.Sensor)

def pick : b.Pick :=
  ⟨_, fun i s => (b i).scan (v.coef i) (v.pivot i) (u i s)⟩

lemma same (i s x y) :
    (v.pick u).Same i s x y ↔
      v.coef i ⬝ᵥ x.2 + u i s x.1 = v.coef i ⬝ᵥ y.2 + u i s y.1 := Iff.rfl

lemma put_fst (i s x a) : ((v.pick u).port i s |>.put x a).1 = x.1 := rfl

lemma put_snd (i s x) (a : (b i).g.S) :
    ((v.pick u).port i s |>.put x a).2 =
      x.2 + Pi.single j (a - (v.coef i ⬝ᵥ x.2 + u i s x.1)) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma put_other (i s x a) {k} (hk : k ≠ j) :
    ((v.pick u).port i s |>.put x a).2 k = x.2 k := by simp [put_snd, hk]

lemma orbit (i s x y) :
    (v.pick u).Orbit i s x y ↔ x.1 = y.1 ∧ ∀ k, k ≠ j → y.2 k = x.2 k := by
  constructor
  · intro h
    unfold Pick.Orbit at h
    rw [← h]
    exact ⟨rfl, fun _ hk => put_other _ _ _ _ _ _ hk⟩
  rintro ⟨a,d⟩
  refine Prod.ext a ?_
  erw [put_snd]
  change x.2 + Pi.single j (v.coef i ⬝ᵥ y.2 + _ - _) = y.2
  rw [a, add_sub_add_right_eq_sub, dot_replace _ j d, add_sub_cancel_left,
    v.pivot, one_mul]
  exact (replace_one j d).symm

lemma single_dot (i x) : (b.single j).coef i ⬝ᵥ x = x j := by
  simp [single]

lemma tag_single_clean (t) :
    ((b.single j).pick 0).tag t = (b.coord j).tag t := by
  funext i s
  unfold Pick.tag
  congr 1
  apply Port.ext
  intro x y
  refine Prod.ext rfl ?_
  change (b i).g.S at y
  rw [put_snd, single_dot]
  change _ = Function.update x.2 j y
  simp only [Pi.zero_apply, add_zero]
  funext k
  by_cases hk : k = j <;> simp [hk]

lemma cold : (v.pick u).tag (-1) = (b.coord j).tag (-1) := by
  rw [← tag_single_clean]
  apply Pick.cold
  intros; rw [orbit, orbit]

lemma hot_single : ((b.single j).pick u).tag 1 = b.row j u := by
  funext i s
  unfold Pick.tag row Bank.row Bank.axis Bank.marker
  rw [Thermal.run_tag, Thermal.run_tag]
  apply Thermal.tag_get _ _ _ zero_le_one
  funext x
  change (b.single j).coef i ⬝ᵥ x.2 + _ = (x.2 + Pi.single j (u i s x.1) : ι → (b i).g.S) j
  rw [single_dot, Pi.add_apply, Pi.single_eq_same]

lemma hot_shear :
    (v.pick u).tag 1 = (((b.single j).pick u).move v.shear).tag 1 := by
  apply Pick.hot
  simp only [Pick.same_move, same, single_dot, self]
  intros; trivial

lemma cold_shear :
    (v.pick u).tag (-1) = (((b.single j).pick u).move v.shear).tag (-1) := by
  apply Pick.cold
  intro i s x y
  simp only [Pick.orbit_move, orbit]
  refine and_congr Iff.rfl (forall_congr' fun k => imp_congr_right (fun hk => ?_))
  rw [v.other _ _ hk, v.other _ _ hk]

lemma hot : (v.pick u).tag 1 = v.endpoint u := by
  rw [hot_shear, Pick.tag_move, hot_single]
  rfl

end Line
end Rig

namespace Voice

variable [Finite R] {r : ℝ}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

namespace Tuned
variable (h : V.Tuned r)
include h

lemma row_iff (u) :
    V.Row j u ↔ V.Sworn ((b.single j).pick u) 1 := by
  constructor
  · intro o
    refine ⟨h.rates.marker, ?_, ?_, ?_⟩
    · rw [Rig.Line.hot_single]; exact o.ok
    · rw [Rig.Line.cold]; exact (h.coord j).ok_cold
    unfold Voice.read
    rw [Rig.Line.hot_single, Rig.Line.cold, b.tag_coord]
    exact congrArg Score2.toScore o.opp
  · intro k
    refine ⟨Rig.Line.hot_single u ▸ k.ok_hot, ?_⟩
    have e := k.opp'
    rw [Rig.Line.hot_single, Rig.Line.cold, b.tag_coord] at e
    exact e

lemma row_zero (j) : V.Row j 0 :=
  (h.row_iff 0).mpr ((h.coord j).congr h.rates.marker (Rig.Line.tag_single_clean _)
    (Rig.Line.tag_single_clean _))

lemma repivot {u} (o : V.Row j u) (k) : V.Row k u := by
  let e := Equiv.swap j k
  have he : e j = k := Equiv.swap_apply_left ..
  let g : b.Auto := fun i =>
    LinearEquiv.piCongrLeft' _ (fun _ => (b i).g.S) e.symm
  have g' (i x a) : g i x a = x (e a) := rfl
  rw [h.row_iff] at o ⊢
  refine (o.move g).congr h.rates.marker (Rig.Pick.hot ?_) (Rig.Pick.cold ?_)
  · intro i s x y
    simp only [Rig.Pick.same_move, Rig.Line.same, Rig.Line.single_dot, g', he]
  intro i s x y
  simp only [Rig.Pick.orbit_move, Rig.Line.orbit, g']
  rw [← e.forall_congr_right]
  simp only [← he, ne_eq, EmbeddingLike.apply_eq_iff_eq]

lemma pick {u} (o : V.Row j u) {k} (v : b.Line k) :
    V.Sworn (v.pick u) 1 :=
  (((h.row_iff _).mp (h.repivot o k)).move v.shear).congr
    h.rates.marker (v.hot_shear u) (v.cold_shear u)

lemma clean (v : b.Line j) : V.Sworn (v.pick 0) 1 :=
  h.pick (h.row_zero j) v

end Tuned
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
