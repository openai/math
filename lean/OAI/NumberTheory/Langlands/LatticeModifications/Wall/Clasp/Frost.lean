module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cameo

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Clasp

open MulOpposite Topology
variable {c : Clasp S} {D : Setting R} {O : Screen D S}

/-- Uniform determination on compact shifts. -/
def Frost (c : Clasp S) (O : Screen D S) (N : Subgroup R.JAll) : Prop :=
  ∀ (T : Prism R.k) {i z}, c.rel T i z →
    ∀ {d d'}, Cohue N d d' → O.reading.pick i d = O.reading.pick i d'

lemma Frost.of_finer {c' : Clasp S} {N} (h : c.Frost O N)
    (fine : ∀ {T i z}, c'.rel T i z → ∃ z', c.rel T i z') :
    c'.Frost O N :=
  fun T _ _ hz => h T (fine hz).choose_spec

lemma Cameo.frost (h : c.Cameo O) (u : IsCompact (c.U : Set R.JAll)) :
    ∃ V ∈ 𝓝 (1 : R.JAll), ∀ N : Subgroup R.JAll, ↑N ⊆ V → c.Frost O N := by
  obtain ⟨α,k,lc,g⟩ := h
  have : CompactSpace c.U := isCompact_iff_compactSpace.mp u
  let f (x : R.JAll × c.U × D.Stone) := k (op x.2.1.val • (op x.1 • x.2.2))
  have lf : IsLocallyConstant f := lc.comp_continuous
    ((continuous_op.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul
      ((continuous_op.comp continuous_fst).smul (continuous_snd.comp continuous_snd)))
  let V : Set R.JAll := {x | ∀ y, f (x,y) = f (1,y)}
  have L : IsLocallyConstant (fun x : R.JAll × c.U × D.Stone => f (1,x.2)) :=
    lf.comp_continuous (continuous_const.prodMk continuous_snd)
  have M := isClosedMap_fst_of_compactSpace.eventually_nhds_fiber
    (p := fun x => f x = f (1,x.2)) 1 (by
      rintro ⟨x,y⟩ (e : x = 1)
      subst x
      exact (lf.eventually_eq _).mp ((L.eventually_eq _).mono fun _ e hf => hf.trans e.symm))
  refine ⟨V,M.mono fun x hx y => hx (x,y) rfl, ?_⟩
  intro N b T i z hz d d' hc
  obtain ⟨j,hj,w⟩ := g T i z hz
  let k' (x : D.Stone) := k (op j • x)
  have co : IsClopen {x | k' x = k' d'} :=
    (lc.comp_continuous ((continuous_const (y := op j)).smul continuous_id')).isClopen_fiber _
  refine w _ _ ((hc _ co ?_).mpr rfl)
  intro a ha x
  have t := b ha (⟨j,hj⟩,x)
  have eq : k' (op a • x) = k' x := t.trans (by simp [f,k'])
  exact (congrArg (· = k' d') eq).to_iff

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
