module

public import OAI.NumberTheory.Langlands.ProtoAdd.Determinant

/-!
# Integral maps form an additive category

Only cyclic (outermost) permutations of three summands are allowed a priori,
but that suffices for pairing. Composition and copairing then follow easily
from the determinant inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd

open scoped Ac
open bip

variable {G : Ac} [Abel G] (P : ProtoAdd G) {X Y Z W : G}
  (x : P.Sym X) (y : P.Sym Y) (z : P.Sym Z)

theorem intg_aid : P.Intg x x (aid X) := P.d_diag x

theorem intg_zero : P.Intg x y 0 := by
  have : (0 : Mor X Y).graph = (⊤ : Sb X).prod ⊥ := by
    ext p; simp [eq_comm]
  rw [Intg, this, d_plus, d_bot, add_zero]

variable {P x y z}

theorem Intg.snd_seq {g : Mor Y Z} (hg : P.Intg y z g) (x : P.Sym X) :
    P.Intg (P.plus x y) z (snd ≫ₐ g) := by
  have : (assoc X Y Z).hom.push (snd ≫ₐ g).graph =
      (⊤ : Sb X).prod g.graph := by
    rw [IsoA.push_eq_pull]
    ext p; simp [assoc]
  rw [Intg, d_plus_top, ← P.d_assoc, this, d_plus, hg.graph]

theorem Intg.fst_seq {g : Mor X Z} (hg : P.Intg x z g) (y : P.Sym Y) :
    P.Intg (P.plus x y) z (fst ≫ₐ g) := by
  have : (swap (bip X Y) Z).hom.push (fst ≫ₐ g).graph =
      (assoc Z X Y).hom.push (((swap X Z).hom.push g.graph).prod ⊤) := by
    rw [IsoA.push_eq_pull, IsoA.push_eq_pull, IsoA.push_eq_pull]
    ext p; simp [assoc, swap]
  rw [Intg, d_plus_top, ← P.d_swap (P.plus x y) z, this,
    P.d_assoc, d_plus, P.d_swap, hg.graph]

theorem Intg.lift {f : Mor X Y} {g : Mor X Z} (hf : P.Intg x y f) (hg : P.Intg x z g) :
    P.Intg x (P.plus y z) (bip.lift f g) := by
  have : (assoc X Y Z).hom.push ((bip.lift (aid (bip X Y)) (fst ≫ₐ g)).push f.graph) =
      (bip.lift f g).graph := by
    have eqn :
        bip.lift (aid X) f ≫ₐ bip.lift (aid (bip X Y)) (fst ≫ₐ g) ≫ₐ (assoc X Y Z).hom =
          bip.lift (aid X) (bip.lift f g) := by
      exact Mor.ext (by simp [assoc])
    rw [← range_graph, ← Mor.seq_push, ← Mor.range_seq, eqn, range_graph]
  rw [Intg, ← this, P.d_assoc, (hg.fst_seq y).graph_push, hf.graph]

theorem Intg.map {f : Mor X Y} {g : Mor Z W} {w : P.Sym W}
    (hf : P.Intg x y f) (hg : P.Intg z w g) :
    P.Intg (P.plus x z) (P.plus y w) (map f g) :=
  (hf.fst_seq z).lift (hg.snd_seq x)

theorem Intg.seq {f : Mor X Y} {g : Mor Y Z}
    (hf : P.Intg x y f) (hg : P.Intg y z g) :
    P.Intg x z (f ≫ₐ g) := by
  let i := bip.map (aid X) g
  have hi : P.Intg (P.plus x y) (P.plus x z) i := (P.intg_aid x).map hg
  have e : bip.lift (aid X) f ≫ₐ i = bip.lift (aid X) (f ≫ₐ g) := Mor.ext (by simp [i])
  have h : f.graph ⊓ i.ker = ⊥ := by
    rw [inf_comm, ← range_graph, ← Mor.push_pull, ← Mor.ker_seq, e,
      (monic_graph _).ker, Mor.push_bot]
  refine hf.graph.ge.trans ((hi.le_push h).trans ?_)
  rw [← range_graph, ← Mor.range_seq, e, range_graph]

theorem Respects.trans {e : IsoA X Y} {i : IsoA Y Z}
    (h : P.Respects x y e) (k : P.Respects y z i) : P.Respects x z (e.trans i) :=
  ⟨h.1.seq k.1, k.2.seq h.2⟩

variable (P x y)

theorem intg_fst : P.Intg (P.plus x y) x fst := by
  simpa using (P.intg_aid x).fst_seq y

theorem intg_snd : P.Intg (P.plus x y) y snd := by
  simpa using (P.intg_aid y).snd_seq x

theorem intg_inl : P.Intg x (P.plus x y) inl := by
  simpa [lift] using (P.intg_aid x).lift (P.intg_zero x y)

theorem intg_inr : P.Intg y (P.plus x y) inr := by
  simpa [lift] using (P.intg_zero y x).lift (P.intg_aid y)

variable {P x y}

theorem Intg.total_le_range {f : Mor X Y} (hf : P.Intg x y f) (hm : f.Monic) :
    P.d x ⊤ ≤ P.d y f.range := by
  simpa using hf.le_push_monic hm ⊤

theorem Intg.desc {f : Mor X Z} {g : Mor Y Z}
    (hf : P.Intg x z f) (hg : P.Intg y z g) :
    P.Intg (P.plus x y) z (desc f g) := by
  let i := bip.lift (aid (bip X Y)) (bip.desc f g)
  have hi : i.Monic := monic_graph _
  have hi₁ : P.Intg x (P.plus (P.plus x y) z) (inl ≫ₐ i) := by
    rw [show inl ≫ₐ i = bip.lift inl f from Mor.ext (by simp [i])]
    exact (P.intg_inl x y).lift hf
  have hi₂ : P.Intg y (P.plus (P.plus x y) z) (inr ≫ₐ i) := by
    rw [show inr ≫ₐ i = bip.lift inr g from Mor.ext (by simp [i])]
    exact (P.intg_inr x y).lift hg
  have hinf : (inl : Mor X (bip X Y)).range ⊓ inr.range = ⊥ := by
    rw [(short_inl ..).exact.range, ← Mor.push_pull, ← Mor.ker_seq, inr_snd, Mor.ker_aid,
      Mor.push_bot]
  have hsup : (inl : Mor X (bip X Y)).range ⊔ inr.range = ⊤ := by
    rw [(short_inr ..).exact.range, ← Mor.pull_push, ← Mor.range_seq, inl_fst, Mor.range_aid,
      Mor.pull_top]
  rw [Intg, d_plus_top, ← range_graph]
  refine (add_le_add (hi₁.total_le_range ((short_inl ..).monic.seq hi))
    (hi₂.total_le_range ((short_inr ..).monic.seq hi))).trans ?_
  rw [Mor.range_seq, Mor.range_seq]
  refine (P.d_super _ _ _).trans ?_
  rw [← hi.push_inf, hinf, Mor.push_bot, d_bot, add_zero,
    ← Mor.push_sup, hsup, Mor.push_top]

theorem Intg.add {f g : Mor X Y} (hf : P.Intg x y f) (hg : P.Intg x y g) :
    P.Intg x y (f+g) := by
  simpa [lift_desc] using ((P.intg_aid x).lift (P.intg_aid x)).seq (hf.desc hg)

theorem Intg.neg {f : Mor X Y} (hf : P.Intg x y f) :
    P.Intg x y (-f) := by
  have he := (hf.desc (P.intg_aid y)).total
  have hk : (bip.desc f (aid Y)).ker = (-f).graph := by
    ext p; simp [neg_eq_iff_add_eq_zero]
  rw [d_plus_top, range_desc, Mor.range_aid, sup_top_eq, hk, add_comm (P.d x _),
    (P.cancellable y (P.d_top_ne_bot y)).add_le_add_iff_left] at he
  exact he

theorem Intg.sub {f g : Mor X Y} (hf : P.Intg x y f) (hg : P.Intg x y g) :
    P.Intg x y (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

variable (P x y z)

theorem intg_iff_columns (f : Mor (bip X Y) Z) :
    P.Intg (P.plus x y) z f ↔ P.Intg x z (inl ≫ₐ f) ∧ P.Intg y z (inr ≫ₐ f) := by
  refine ⟨fun h => ⟨(P.intg_inl x y).seq h, (P.intg_inr x y).seq h⟩, fun h => ?_⟩
  simpa using h.1.desc h.2

theorem intg_iff_rows (f : Mor X (bip Y Z)) :
    P.Intg x (P.plus y z) f ↔ P.Intg x y (f ≫ₐ fst) ∧ P.Intg x z (f ≫ₐ snd) := by
  refine ⟨fun h => ⟨h.seq (P.intg_fst y z), h.seq (P.intg_snd y z)⟩, fun h => ?_⟩
  simpa using h.1.lift h.2

theorem respects_refl : P.Respects x x (IsoA.refl X) := ⟨P.intg_aid x, P.intg_aid x⟩

theorem respects_swap : P.Respects (P.plus x y) (P.plus y x) (swap X Y) :=
  ⟨(P.intg_snd x y).lift (P.intg_fst x y), (P.intg_snd y x).lift (P.intg_fst y x)⟩

theorem respects_assoc :
    P.Respects (P.plus (P.plus x y) z) (P.plus x (P.plus y z)) (assoc X Y Z) :=
  ⟨((P.intg_fst x y).fst_seq z).lift
      (((P.intg_snd x y).fst_seq z).lift (P.intg_snd _ z)),
    ((P.intg_fst x _).lift ((P.intg_fst y z).snd_seq x)).lift
      ((P.intg_snd y z).snd_seq x)⟩

variable {P x y z}

theorem Respects.bip {w : P.Sym W} {e : IsoA X Y} {i : IsoA Z W}
    (h : P.Respects x y e) (k : P.Respects z w i) :
    P.Respects (P.plus x z) (P.plus y w) (bip.iso e i) :=
  ⟨h.1.map k.1, h.2.map k.2⟩

end OAI.NumberTheory.Langlands.ProtoAdd
