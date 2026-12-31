module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor.Response

/-!
# Infinitesimal rotations: Lie operators

Responses are unique because on detected cuts a jet of differential
zero evaluates to something tiny. To see this, we use as pseudolog a
jet of differential the identity, constructed to have dust evaluations,
and combine it with finitely many representation deviations to make a
scalar cutoff vanishing only at the identity.

Hence every Lie coordinate yields an operator, linear in that
coordinate, natural upon passing to smaller quotients. In Gram space
plain shifts can be expanded by differentiating.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius MatInner
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ}
variable [CompactSpace G]
variable (M : Motor S d)
variable {i j : Node S} {X : UDual G}

open Kernel
variable {c : Cut G}

private lemma log_jet (hc : c.Detected S) :
    ∃ u : c.H → LieAlg c.H, Jet u 1 ∧ ∀ i, M.Z.Dust (u ∘ atNode c i) := by
  let b := stdOrthonormalBasis ℝ (LieAlg c.H)
  choose J hJ using fun j => M.response hc (b j)
  choose f hf ef using hJ
  refine ⟨_,jet_basis b hf 1,fun i => ?_⟩
  exact Zoom.dust_sum _ (fun j _ =>
    (ef j i).1.map (ContinuousLinearMap.toSpanSingleton ℝ (b j)))

private lemma cutoff (hc : c.Detected S) (i : Node S)
    {u : c.H → LieAlg c.H} (hu : Jet u 1) (du : M.Z.Dust (u ∘ atNode c i)) :
    ∃ p, M.Z.Dust p ∧ ∀ x, p x = (0 : ℝ) → atNode c i x = 1 := by
  -- Work on sample space directly.
  let R := {p : Sample S → ℝ // M.Z.Dust p}
  let U := interior {x : Sample S | u (atNode c i x) = 0 → atNode c i x = 1}
  have cU : IsOpen U := isOpen_interior
  have cover (x : Sample S) (hx : x ∈ Uᶜ) : ∃ r : R, r.val x ≠ 0 := by
    by_contra! h
    have e : atNode c i x = 1 := by
      apply hc
      intro X hv o
      have h' : ‖shift i X 0 x‖ = 0 := h ⟨_,(M.shift_dust hv i 0).norm⟩
      rw [norm_eq_zero,shift_zero,sub_eq_zero] at h'
      exact (o.eq _).trans h'
    have l : Tendsto (atNode c i) (𝓝 x) (𝓝 1) := by
      rw [← e]; exact (atNode_cont ..).continuousAt
    exact hx (mem_interior_iff_mem_nhds.mpr (l.eventually hu.local_inj))
  obtain ⟨s,hs⟩ := cU.isClosed_compl.isCompact.elim_finite_subcover
    (fun r : R => {x | r.val x ≠ 0})
    (fun r => (isClosed_eq r.prop.light.cont continuous_const).isOpen_compl)
    (fun x hx => mem_iUnion.mpr (cover x hx))
  refine ⟨_,du.norm.add (Zoom.dust_sum s (fun r _ => r.prop.norm)),fun x e => ?_⟩
  obtain ⟨z,h⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp e
  by_cases k : x ∈ U
  · exact interior_subset k (norm_eq_zero.mp z)
  obtain ⟨r,m,w⟩ := mem_iUnion₂.mp (hs k)
  exact (w (norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => norm_nonneg _)).mp h r m))).elim

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {f g : c.H → F} {L : LieAlg c.H →L[ℝ] F}

private lemma negligible (hc : c.Detected S) (i : Node S) (hf : Jet f 0) :
    M.Z.Tiny (f ∘ atNode c i) := by
  obtain ⟨u,hu,h⟩ := M.log_jet hc
  obtain ⟨p,hp,e⟩ := M.cutoff hc i hu (h i)
  refine hp.drop (h i).light (hf.cont.comp (atNode_cont ..)) (fun ε he x hx => ?_)
  have l : Tendsto (atNode c i) (𝓝 x) (𝓝 1) := by
    rw [← e x hx]; exact (atNode_cont ..).continuousAt
  exact l.eventually (hu.negligible hf he)

lemma jet_eq (hc : c.Detected S) (hf : Jet f L) (hg : Jet g L) (i : Node S) :
    M.Z.vec (f ∘ atNode c i) = M.Z.vec (g ∘ atNode c i) :=
  have h : Jet (fun x => f x - g x) 0 := by rw [← sub_self L]; exact hf.sub hg
  Zoom.Tiny.eq (M.negligible hc i h)

variable {M}

lemma Response.unique (hc : c.Detected S) {x : LieAlg c.H} {J K : M.V →L[ℝ] M.V}
    (h : M.Response c x J) (k : M.Response c x K) : J = K := by
  obtain ⟨_,hf,a⟩ := h
  obtain ⟨_,hg,b⟩ := k
  exact M.op_ext fun i => Subtype.ext ((a i).2.symm.trans
    ((M.jet_eq hc hf hg i).trans (b i).2))

variable (M)

private def op (c : Cut G) (hc : c.Detected S) : LieAlg c.H →ₗ[ℝ] (M.V →L[ℝ] M.V) where
  toFun x := (M.response hc x).choose
  map_add' x y := Response.unique hc (M.response hc _).choose_spec
    ((M.response hc x).choose_spec.add (M.response hc y).choose_spec)
  map_smul' a x := Response.unique hc (M.response hc _).choose_spec
    ((M.response hc x).choose_spec.smul a)

open Classical in
@[no_expose] def turn (c : Cut G) : LieAlg c.H →ₗ[ℝ] (M.V →L[ℝ] M.V) :=
  if hc : c.Detected S then M.op c hc else 0

lemma turn_response (hc : c.Detected S) (x) : M.Response c x (M.turn c x) := by
  rw [turn,dite_eq_left hc]
  exact (M.response hc x).choose_spec

lemma natural {b : Cut G} (hc : c.Detected S) (hb : b.Detected S)
    (q : c.H →ₜ* b.H) (p : ∀ g, q (c.q g) = b.q g)
    (x : LieAlg c.H) (y : LieAlg b.H) (e : ∀ z, ⟪x,z⟫ = ⟪y,LieAlg.map q z⟫) :
    M.turn c x = M.turn b y := by
  obtain ⟨f,hf,h⟩ := M.turn_response hb y
  apply Response.unique hc (M.turn_response hc x)
  refine ⟨_,hf.pull q (innerSL ℝ x) (fun z => (e z).symm), fun i => ?_⟩
  rw [show (fun g => f (q g)) ∘ atNode c i = f ∘ atNode b i by
    funext; simp [atNode,p]]
  exact h i

lemma expand (hc : c.Detected S) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (LieAlg c.H)) (o : OnCut c X) (i : Node S) :
    M.Z.vec (shift i X 0) =
      ∑ j, M.Z.tens (o.diff (b j)) (M.turn c (b j) (M.seed i)).val := by
  choose f hf e using (fun j => M.turn_response hc (b j))
  calc
    _ = M.Z.vec ((fun g => o.ρ g - 1) ∘ atNode c i) := by
      congr 1; funext; simp [shift_zero,atNode,o.eq]
    _ = M.Z.vec (fun x => ∑ j, f j (atNode c i x) • o.diff (b j)) :=
      M.jet_eq hc o.jet (jet_basis b hf o.lin) i
    _ = _ := by
      rw [Zoom.vec_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [← (e j i).2]; exact (Zoom.tens_vec _ (e j i).1.light).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor
