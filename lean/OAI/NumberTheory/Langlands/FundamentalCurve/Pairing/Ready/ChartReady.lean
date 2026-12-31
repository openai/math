module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanRate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Hub
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold.FoldHub

/-! # Ordinary chart and hub are ready -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] {n : ℕ} {K : Kit k}
variable {P : Type}


namespace Ready

variable {res sep : Bool}

theorem stack {U : Setup (K.g.stack (K.ord n).c) P}
    (hf : K.g.Funded K.s (AlgHom.id _ _) (U.dec (K.g.origin _)))
    (hv : U.ord.VisCut (K.g.origin _) K.g.read) :
    Ready U (K.g.origin _) (K.full (K.ord n)) where
  funded := hf
  cutoff := ⟨1,K.cutoff_ord _,fun _ => Orders.Denom.one⟩
  vis := hv
  fold := Shadow.Stage.Fold.exists_arrow

theorem board {U : Setup ((K.g.curve res).stage sep (K.ord n).c) P}
    (hf : K.g.Funded K.s (AlgHom.id _ _) (U.dec (K.g.board res sep _)))
    (hv : U.ord.VisCut (K.g.board res sep _) K.g.read) :
    Ready U (K.g.board res sep _) (K.full (K.ord n)) where
  funded := hf
  cutoff := ⟨1,K.cutoff_ord _,fun _ => Orders.Denom.one⟩
  vis := hv
  fold f := f.exists_board ..

variable {U : Setup ((K.g.curve false).stage true (K.ord n).c) P}

theorem cut_panel [(K.g.curve false).TubeLaw] (b : Bunch K.G.Z n) :
    ∃ Q : K.g.Cut b.c, Q.ker = K.g.clusterIdeal b ∧
      ∃ F : Panel K b Q.hub.base.unop, F.cut.hom = Q.val := by
  let r := K.g.plan b.diag
  have h : K.g.clusterIdeal b ≤ RingHom.ker (K.g.map r) := by
    rw [← K.g.coeff_gridSub (res := false), Game.clusterIdeal_le_ker_iff, K.g.subst_gridSub]
    intro i j he
    rw [b.diag_label,b.diag_label,he]
    exact (Frame.TubeLaw.equiv _).refl _
  have van (p) (x) (hx : x ∈ K.g.clusterIdeal b) : K.eval b p x = 0 := by
    apply K.g.model.move_injective ((K.g.subst b.diag).wireMove r)
    rw [map_zero,K.eval_eq,←K.diag_act,←K.g.read_map,RingHom.mem_ker.mp (h hx),map_zero]
  let Q := Game.Cut.quotient K.g (K.g.clusterIdeal b)
  let F : Panel K b Q.hub.base.unop :=
    { cut := CommAlgCat.ofHom Q.val
      surjective := Q.onto
      eval := fun p => Ideal.Quotient.liftₐ _ _ (van p)
      eval_cut := fun _ _ => rfl }
  exact ⟨Q,Game.Cut.ker_quotient _,F,rfl⟩

theorem hub (h : Ready U (K.g.board false true _) (K.full (K.ord n)))
    (b : Bunch K.G.Z n) (Q : K.g.Cut b.c) (hQ : Q.ker = K.g.clusterIdeal b)
    (F : Panel K b Q.hub.base.unop) (hF : F.cut.hom = Q.val)
    (cutoff : ∃ x, K.Cutoff b x ∧ ∀ j, U.ord.Denom Q.hub (Q.val (x j))) :
    Ready U Q.hub F := by
  let r := K.g.plan (b.column b.rep)
  let f := Q.spoke hQ b.idx_rep r
  have e : coeff (baseMap f) = F.cut.hom.comp (K.g.map r) := by
    rw [hF]; exact Q.coeff_spoke ..
  refine ⟨h.funded.map (U.family.hom f) r e.symm, ?_, ?_, ?_⟩
  · rw [← hF] at cutoff
    exact cutoff
  · let s := K.column b _ b.idx_rep r
    apply h.vis.pull f
    intro p
    rw [e]
    refine ⟨s.act p,s.wire,fun x => (F.eval_cut p _).trans (s.eval p x)⟩
  · intro g
    rw [hF]
    exact g.exists_hub Q hQ

end Ready

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
