module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ControlTransfer

/-!
# Equivalences of individual tiles

Two-way simulation at zero cost. Adapts Conjecture.Template.Close.Stereo etc.
(in particular curtain product and row arguments from Stereo).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Matrix
open GHZ (Tile)
open scoped Classical Kronecker

section

variable {X Y : Type}

def SendsLow (f : ValuationType) (t : ℝ) (p q : Tile X) : Prop :=
  ∃ E, f.Low t p.gen.portLayout q.gen.portLayout E 0 ∧ q.gen.mat * E = p.gen.mat

def TileEquivalent (f : ValuationType) (t : ℝ) (p q : Tile X) : Prop :=
  p.pay = q.pay ∧ SendsLow f t p q ∧ SendsLow f t q p

variable {f : ValuationType} {t : ℝ} {p q r : Tile X}

lemma SendsLow.trans (h : SendsLow f t p q) (k : SendsLow f t q r) : SendsLow f t p r := by
  obtain ⟨_,w,x⟩ := h
  obtain ⟨_,z,y⟩ := k
  exact ⟨_,low_mul z w,by rw [← Matrix.mul_assoc, y, x]⟩

namespace TileEquivalent

lemma refl (p : Tile X) : TileEquivalent f t p p :=
  have h : SendsLow f t p p := ⟨_,low_one,Matrix.mul_one _⟩
  ⟨rfl,h,h⟩

lemma symm (h : TileEquivalent f t p q) : TileEquivalent f t q p := ⟨h.1.symm,h.2.2,h.2.1⟩

lemma trans (h : TileEquivalent f t p q) (k : TileEquivalent f t q r) : TileEquivalent f t p r :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,k.2.2.trans h.2.2⟩

lemma via (hp : p.pay = q.pay)
    {E F}
    (e : f.Low t q.gen.portLayout p.gen.portLayout E 0)
    (g : f.Low t p.gen.portLayout q.gen.portLayout F 0)
    [DecidableEq p.gen.portLayout.port]
    (h : E * F = 1) (v : p.gen.mat * E = q.gen.mat) : TileEquivalent f t p q :=
  ⟨hp, ⟨_, g, by rw [← v, Matrix.mul_assoc, h, Matrix.mul_one]⟩, _, e, v⟩

lemma probe (hp : p.pay = q.pay)
    {s : p.gen.portLayout.port → q.gen.portLayout.port} (hi : Function.Injective s)
    (hl : p.gen.portLayout.net.Local q.gen.portLayout.net s)
    (v : p.gen.mat * Presentation.probe s = q.gen.mat) :
    TileEquivalent f t p q := by
  have e := low_probe (t := t) (f := f) hi hl
  apply via hp e (low_transpose e) _ v
  rw [mul_probe]
  ext
  simp [probe_apply,hi.eq_iff,one_apply]

lemma iso (e : p.gen.portLayout.port ≃ q.gen.portLayout.port)
    (hl : p.gen.portLayout.net.Local q.gen.portLayout.net e)
    (hp : p.pay = q.pay)
    (v : ∀ x z, q.gen.mat x (e z) = p.gen.mat x z) :
    TileEquivalent f t p q := by
  apply probe hp e.injective hl
  ext x z
  obtain ⟨z,rfl⟩ := e.surjective z
  simp [Matrix.mul_apply,probe_apply,v]

end TileEquivalent

lemma SendsLow.push [Fintype X] (h : SendsLow f t p q) (M : Matrix Y X ℂ) (hM : Surj M) :
    SendsLow f t (p.push M hM) (q.push M hM) := by
  obtain ⟨E,w,v⟩ := h
  exact ⟨E,w,(Matrix.mul_assoc ..).trans (congrArg (M * ·) v)⟩

namespace TileEquivalent

lemma push [Fintype X] (h : TileEquivalent f t p q) (M : Matrix Y X ℂ) (hM : Surj M) :
    TileEquivalent f t (p.push M hM) (q.push M hM) :=
  ⟨h.1,h.2.1.push ..,h.2.2.push ..⟩

lemma inverse [Fintype X] [DecidableEq X]
    (M N : Matrix X X ℂ) (hM hN) (hinv : M * N = 1)
    (h : TileEquivalent f t (p.push N hN) q) : TileEquivalent f t (q.push M hM) p := by
  refine (h.push M hM).symm.trans ?_
  exact iso (.refl _) (fun _ _ _ k => k) rfl (by
    change ∀ x z, p.gen.mat x z = (M * (N * p.gen.mat)) x z
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]; intros; rfl)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma diag (a : ℝ) :
    TileEquivalent f t (Tile.curtain X a a) (Tile.wire X a) := by
  apply symm
  refine probe ?_ (s := fun x => (x,x)) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ _ h => ⟨h,h⟩) ?_
  · simp [Tile.curtain, Tile.wire]
  · rw [show (Tile.wire X a).gen.mat = (Gen.wire a X).mat from rfl,
      Gen.wire_mat, Matrix.one_mul]
    ext
    rw [probe_apply, Tile.curtain_mat]
    simp [eq_comm]

open GHZ.Tile

lemma curtain_rows (e : X ≃ Y) (a b : ℝ) :
    TileEquivalent f t ((curtain X a b).rows e.symm) (curtain Y a b) := by
  refine iso (e.prodCongr e)
    (fun _ _ _ h => ⟨fun k => congrArg e (h.1 k), fun k => congrArg e (h.2 k)⟩) ?_ ?_
  · simp only [rows, curtain, Fintype.card_congr e]
  · intro y p
    obtain ⟨x, rfl⟩ := e.surjective y
    change _ = (curtain X a b).gen.mat (e.symm (e x)) p
    rw [e.symm_apply_apply, curtain_mat, curtain_mat]
    change (if (e.prodCongr e) p = (e.prodCongr e) (x,x) then _ else _) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]

lemma prod_curtain (a b : ℝ) :
    TileEquivalent f t ((curtain X a b).prod (curtain Y a b)) (curtain (X × Y) a b) := by
  refine iso (.prodProdProdComm X X Y Y)
    (fun _ _ _ h => ⟨fun k => Prod.ext (h.1.1 k) (h.2.1 k),
      fun k => Prod.ext (h.1.2 k) (h.2.2 k)⟩) ?_ ?_
  · simp only [prod, curtain, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity : (Fintype.card X : ℝ) ≠ 0)
        (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
    ring
  · rintro ⟨x,y⟩ ⟨⟨u,w⟩,v,z⟩
    change X at u w; change Y at v z
    change (curtain (X × Y) a b).gen.mat _ ((u,v),(w,z)) =
      (curtain X a b).gen.mat x _ * (curtain Y a b).gen.mat y _
    simp [curtain_mat]
    split_ifs <;> grind

lemma triple_rows (g : AddCommGroup X) (k : AddCommGroup Y)
    (e : X ≃ Y) (he : ∀ x y, e (x+y) = e x + e y) (a b : ℝ) :
    TileEquivalent f t ((triple g a b).rows e.symm) (triple k a b) := by
  refine iso (e.prodCongr (e.prodCongr e))
    (fun _ _ _ h => ⟨fun s => congrArg e (h.1 s),
      fun s => congrArg e (h.2.1 s), fun s => congrArg e (h.2.2 s)⟩) ?_ ?_
  · simp only [rows, triple, Fintype.card_congr e]
  · rintro x ⟨y,z,w⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    change (triple k a b).gen.mat _ (e y, e z, e w) =
      (triple g a b).gen.mat (e.symm (e x)) _
    simp [triple_mat,← he,Fintype.card_congr e]

lemma pane_rows (g : AddCommGroup X) (k : AddCommGroup Y)
    (e : X ≃ Y) (a b : ℝ) (he : b < a → ∀ x y, e (x+y) = e x + e y) :
    TileEquivalent f t ((pane g a b).rows e.symm) (pane k a b) := by
  unfold pane
  split
  · apply curtain_rows
  · next h => exact triple_rows _ _ _ (he (not_le.mp h)) ..

lemma prod_pane (g : AddCommGroup X) (k : AddCommGroup Y) (a b : ℝ) :
    TileEquivalent f t ((pane g a b).prod (pane k a b)) (pane (prodAdd g k) a b) := by
  unfold pane
  split
  · apply prod_curtain
  refine iso ((Equiv.prodProdProdComm X (X × X) Y (Y × Y)).trans
      ((Equiv.refl _).prodCongr (.prodProdProdComm ..)))
    (fun _ _ _ h => ⟨fun s => Prod.ext (h.1.1 s) (h.2.1 s),
      fun s => Prod.ext (h.1.2.1 s) (h.2.2.1 s), fun s => Prod.ext (h.1.2.2 s) (h.2.2.2 s)⟩) ?_ ?_
  · simp only [prod, triple, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity : (Fintype.card X : ℝ) ≠ 0)
        (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
    ring
  · rintro ⟨x,y⟩ ⟨⟨u,v,w⟩,i,j,l⟩
    change (triple (prodAdd g k) b a).gen.mat (x,y) ((u,i),(v,j),(w,l)) =
      (triple g b a).gen.mat x _ * (triple k b a).gen.mat y _
    simp [triple_mat,prodAdd]
    split_ifs <;> grind

variable {g : AddCommGroup X} (F : Table g) (hX : f.Allows (Fintype.card X))
include hX

lemma turn_wire (a : ℝ) (hs) :
    TileEquivalent f t ((Tile.wire X a).push F.wing hs) (Tile.wire X a) := by
  apply symm
  refine via rfl (low_atom a (F.on_wing hX)) (low_atom a (F.dual.on_wing hX)) ?_ ?_
  · rw [Table.wing_dual]; exact F.mul_conjTranspose
  · change (1 : Matrix X X ℂ) * F.wing = F.wing * (1 : Matrix X X ℂ)
    rw [Matrix.one_mul, Matrix.mul_one]

lemma turn_curtain (a b : ℝ) (hs) :
    TileEquivalent f t ((Tile.curtain X a b).push F.wing hs) (triple g a b) := by
  let p := (Tile.curtain X a b).push F.wing hs
  let q := triple g a b
  let s : X × X → X × X × X := fun z => (z.1,z.2,z.2)
  have hi : Function.Injective s := Function.LeftInverse.injective
    (g := fun z => (z.1,z.2.1)) fun _ => rfl
  have d : f.Low t q.gen.portLayout p.gen.portLayout (Presentation.probe s) 0 :=
    low_probe hi fun _ _ _ h => ⟨h.1,h.2,h.2⟩
  have l {M : Matrix X X ℂ} (h : f.On M 1) :
      f.Low t q.gen.portLayout q.gen.portLayout (M ⊗ₖ (M ⊗ₖ M)) 0 :=
    low_kron (low_atom a h) (low_kron (low_atom b h) (low_atom b h))
  refine via rfl (low_mul d (l (F.dual.on_wing hX))) (low_mul (l (F.on_wing hX))
    (low_transpose d)) ?_ ?_
  · have H : (F.dual.wing ⊗ₖ (F.dual.wing ⊗ₖ F.dual.wing)) *
        ((F.wing ⊗ₖ (F.wing ⊗ₖ F.wing)) * (Presentation.probe s)ᵀ) = (Presentation.probe s)ᵀ := by
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Table.wing_dual, Table.conjTranspose_mul, one_kronecker_one, one_kronecker_one, Matrix.one_mul]
    rw [Matrix.mul_assoc,H,mul_probe]
    ext
    simp [one_apply,probe_apply,hi.eq_iff]
  · change (F.wing * (show Matrix X (X × X) ℂ from (Tile.curtain X a b).gen.mat)) *
      (Presentation.probe s * (F.dual.wing ⊗ₖ (F.dual.wing ⊗ₖ F.dual.wing))) =
      (show Matrix X (X × X × X) ℂ from (triple g a b).gen.mat)
    rw [Matrix.mul_assoc, probe_mul, Table.wing_dual]
    ext x ⟨y,z,w⟩
    dsimp only
    erw [triple_mat, ← add_assoc, ← F.triple, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (F.wing x k * ·) ?_
    erw [Matrix.mul_apply, Finset.sum_eq_single (k,k)]
    · simp [curtain_mat, s, kroneckerMap_apply, mul_assoc]
    · intro v _ hv
      rw [curtain_mat,ite_eq_right hv,zero_mul]
    · simp

lemma turn (a b : ℝ) (hs) :
    TileEquivalent f t ((pane F.freq a b).push F.wing hs) (pane g b a) := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [pane_of_le _ h.le,pane_of_gt _ h]
    exact turn_curtain F hX _ _ _
  · rw [pane_of_le _ le_rfl,pane_of_le _ le_rfl]
    exact ((diag a).push ..).trans ((turn_wire F hX a _).trans (diag a).symm)
  · rw [pane_of_gt _ h,pane_of_le _ h.le]
    have hi : F.dual.wing * F.wing = 1 := by simp
    exact inverse _ _ _
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,hi⟩)
      (mul_eq_one_comm.mp hi) (turn_curtain F.dual hX _ _ _)

end TileEquivalent
end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
