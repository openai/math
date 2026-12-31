module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootExtend
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.NumberTheory.Langlands.WireSys.ActAverage
import OAI.NumberTheory.Langlands.WireSys.GenerateAttain
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Fixed elements of a root-generated system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open MeasureTheory.Langlands

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}

variable [S.Independent] [S.Attained] {f : R.Emb S} (eff : EffectiveTheorem.{v})

attribute [local instance 90] polishSpace_of_lc

private def Far (x : S.pred Y) (d : ℝ) : Set S.Sub :=
  {U | U.sys.Attained ∧ ∀ y, U.mem y → d ≤ dist x y}

omit [S.Independent] in
private theorem maximal_far {x : S.pred Y} {d : ℝ} {U : S.Sub} (h : U ∈ Far x d) :
    ∃ V, U ≤ V ∧ Maximal (· ∈ Far x d) V := by
  apply zorn_le_nonempty₀ _ _ _ h
  intro c hc hr v hv
  have : Nonempty c := ⟨⟨v,hv⟩⟩
  let W : c → S.Sub := Subtype.val
  have hdir : Directed (· ≤ ·) W := by
    intro i j
    obtain ⟨k,hk,hi,hj⟩ := hr.directedOn _ i.property _ j.property
    exact ⟨⟨k,hk⟩,hi,hj⟩
  refine ⟨(⨆ i, W i).attain, ⟨inferInstance, ?_⟩,
    fun z hz => (le_iSup W ⟨z,hz⟩).trans (Sub.le_attain _)⟩
  intro y hy
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i,z,hz,hd⟩ := (Sub.mem_attain_iSup_of_directed hdir
    (fun i => (hc i.property).1)).mp hy ε hε
  exact ((hc i.property).2 z hz).trans ((dist_triangle x y z).trans (by gcongr))

include eff

theorem RootGen.extend_self (hf : f.RootGen) (i : R.Emb T) (j : T.Emb S)
    (h : j.comp i = f) (k : T.Emb T) (hk : k.comp i = i) :
    ∃ e : S.Emb S, e.comp f = f ∧ e.comp j = j.comp k := by
  subst f
  obtain ⟨e,he⟩ := RootGen.extend_over (g := j.comp k) eff i hf (by
    rw [comp_assoc, hk]
    intro _ _ _ _ _ _ _ _ _ hs; exact hs)
  exact ⟨e, by rw [← comp_assoc, he, comp_assoc, hk], he⟩

private theorem far_add (hf : f.RootGen) {x : S.pred Y} {d : ℝ}
    (hx : ∀ e : S.Emb S, e.comp f = f → e x = x)
    {U V : S.Sub} [V.sys.Attained]
    (j : R.Emb U.sys) (hj : U.incl.comp j = f)
    (i : U.sys.Emb V.sys) (hi : V.incl.comp i = U.incl)
    (fixed : ∀ y : V.sys.pred Y, (∀ k : V.sys.Emb V.sys, k.comp i = i → k y = y) → i.range.mem y)
    (h : U ∈ Far x d) :
    V ∈ Far x d := by
  obtain ⟨y,hy,near,symm⟩ := V.exists_nearest x
  refine ⟨inferInstance, fun z hz => le_trans (h.2 y ?_) (near z hz)⟩
  let v : V.sys.pred Y := ⟨y,hy⟩
  obtain ⟨w,hw⟩ := fixed v (by
    intro k hk
    obtain ⟨e,he₁,he₂⟩ := hf.extend_self eff (i.comp j) V.incl
      (by rw [← comp_assoc, hi, hj]) k (by rw [← comp_assoc, hk])
    apply V.incl.injective
    rw [← comp_app, ← he₂]
    apply symm e (hx e he₁)
    rw [← image_le_iff]
    simpa [← he₂, range_comp] using V.incl.range_comp_le k)
  change U.mem (V.incl v)
  rw [← hw, ← comp_app, hi]
  exact U.incl_mem w

/-- The predicates invariant under all self embeddings over the base are
precisely the predicates of the base. Maximize the subsystem having the
same distance to a given invariant predicate; adjoining one more root
doesn't change this distance (nearest predicate can be taken deck invariant). -/
theorem RootGen.fixed [R.Attained] (hf : f.RootGen) (x : S.pred Y)
    (hx : ∀ e : S.Emb S, e.comp f = f → e x = x) :
    f.range.mem x := by
  have := f.attainClosed_range.attained
  obtain ⟨y,hy,near,-⟩ := f.range.exists_nearest x
  obtain ⟨U,hu,max⟩ := maximal_far (U := f.range) ⟨inferInstance, near⟩
  have := max.1.1
  let j := U.lift f (range_le_iff.mp hu)
  have cap : f.Captures U := by
    refine ⟨hu, ?_⟩
    intro G _ _ _ _ _ X p u hp hs
    have hb := hp.emb j
    have hs' : S.Splits X (U.incl.label (j.label p)) u := by
      rw [← comp_label, show U.incl.comp j = f from ext fun _ => rfl]
      exact hs
    have add := far_add eff hf hx j (ext fun _ => rfl) _ (incl_comp_toHullLabel ..)
      ((hs'.isRoot_toHullLabel hb.pos).invariants eff hb) max.1
    have le : U ≤ U.incl.hullLabel u := by simpa using U.incl.range_le_hullLabel u
    exact (U.incl.hullLabel_has u).mono (max.2 add le)
  have top := hf U.attainClosed_of_attained cap
  have h := max.1.2 x (by simp [top])
  rw [dist_self, dist_le_zero] at h
  exact h ▸ hy

end OAI.NumberTheory.Langlands.WireSys.Emb
