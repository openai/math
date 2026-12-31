module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BranchAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BranchCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Explodes

/-!
# Fusion and comparison with self

Fix tie outcome and demand probe measures agree. This can be done
at every branch parameter by support transport. Large exceptional
mass gives points l with unbounded possible matched mass in every
neighborhood. Each such point forces probe fusion by right rotation.

Whenever the probe measures predict the exceptional measure at the tie,
along-branch transport then gives domination and equality off such
singularities. Hence comparison between tie exceptional measure
and self by triangle.

Cf. P2 §§U5.2, U10.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
variable {I : Type} {z : I → ℝ} {x y : I} {X : Edges D I} {B : ℝ → Edges D I}

namespace Sweep

private lemma addresses_univ (z : I → ℝ) {a b : I} (ne : a ≠ b) :
    addresses (D := D) z a b = univ := by
  rw [addresses_eq ne, finite_allowed]

private lemma addresses_self (z : I → ℝ) (a : I) :
    addresses (D := D) z a a = {1}ᶜ := by
  simp only [addresses,finite_allowed,univ_inter,true_implies]
  rfl

private structure Index (x y : I) (X : Edges D I) (B : ℝ → Edges D I) (u : X.space) where
  r : ℝ
  gt : 1 < r
  v : (B r).space
  tracks : Tracks x y X u (B r) v

variable (S : Sweep z x y X B) {u : X.space}

private def path (a b : I) (i : Index x y X B u) : Measure D :=
  (B i.r).S a b i.v

local notation "p" => path (x:=x) (y:=y) (B:=B) (u:=u)

include S

private lemma singular : ∃ d, Explodes (p x y) d := by
  by_contra! h
  obtain ⟨a,ha,b⟩ := massBound (isCompact_slice 0) (fun d _ => h d)
  obtain ⟨r,hr,large⟩ := exists_gt (max 1 (a.toReal / period D)) |>.imp
    (fun _ => max_lt_iff.mp)
  obtain ⟨v,hv⟩ := S.match_tie hr u
  have b' : (B r).S x y v (slice 0) ≤ a := b ⟨r,hr,v,hv⟩
  rw [S.totals r hr x y S.ne v 0 ⟨1,time_one⟩] at b'
  apply b'.not_gt
  rw [ENNReal.lt_ofReal_iff_toReal_lt ha.ne]
  simpa [S.hx,S.hy,branchExtra,isPair] using (div_lt_iff₀' period_pos).mp large

private lemma ker {d : D} (e : Explodes (p x y) d) : time d = 0 := by
  by_contra ne
  apply e ((isClopen_slice (time d)).isOpen.mem_nhds (show d ∈ slice (time d) from rfl))
  refine ⟨ENNReal.ofReal (period D * (min (z x) (Real.exp (time d) * z y) + 0)),
    ENNReal.ofReal_lt_top, fun i => ?_⟩
  rw [path, S.totals _ i.gt x y S.ne i.v _ ⟨d,rfl⟩, ite_eq_right ne]

private lemma rev {d : D} (e : Explodes (p x y) d) : Explodes (p y x) d⁻¹ :=
  e.inv (show allowed (z x) (z y) ∈ 𝓝 d by rw [finite_allowed]; exact univ_mem)
    (fun i _ k s _ => (S.good _ i.gt).reverse_lower S.ne i.v k s)

omit [AtPrime D] in
private lemma tri (a b c : I) (i : Index x y X B u) :
    MassTriangle (addresses z a b) (addresses z b c) (addresses z a c)
      (p a b i) (p b c i) (p a c i) :=
  (S.good _ i.gt).triangle a b c i.v

private lemma transfer {a b k : I} (kx : k ≠ x) (ky : k ≠ y)
    (ka : k ≠ a) (kb : k ≠ b) (ab : a ≠ b)
    {d : D} (e : Explodes (p a b) d) :
    X.S k a u ≤ (X.S k b u).map (· * d⁻¹) := by
  have np (t) : ¬isPair x y k t := by simp [isPair,kx,ky]
  have t := S.tri (u:=u) k a b
  rw [addresses_univ z ka, addresses_univ z ab, addresses_univ z kb] at t
  refine (S.tie.local_finite ka u).le_of_compact isOpen_univ (fun K c s => ?_)
  have m : Measurable (· * d⁻¹) := (continuous_id'.mul continuous_const).measurable
  rw [Measure.map_apply m c.measurableSet]
  have le := e.mul t univ_mem c s isOpen_univ subset_rfl (subset_univ _)
    (a:= X.S k a u K) (fun i => by rw [i.tracks _ _ ka (np a)]; exact le_rfl)
    (S.tie.local_finite kb u).loc (fun i _ _ _ => by rw [i.tracks _ _ kb (np b)]; exact le_rfl)
  refine le.trans (measure_mono ?_)
  rintro _ ⟨w,hw,_,rfl,rfl⟩
  simpa

private lemma fuses {l : kerTime D} (e : Explodes (p x y) (l:D)) :
    Fuses x y X u l := by
  intro k kx ky f hf
  have m (d : D) : Measurable (· * d) := (continuous_id'.mul continuous_const).measurable
  have eq : X.S k y u = (X.S k x u).map (· * (l:D)) := by
    apply le_antisymm
    · simpa using S.transfer kx ky ky kx S.ne.symm (S.rev e)
    · have h := Measure.map_mono (S.transfer kx ky kx ky S.ne e) (m (l:D))
      rw [Measure.map_map (m _) (m _),
        show (· * (l:D)) ∘ (· * (l:D)⁻¹) = id from funext fun _ => by simp,
        Measure.map_id] at h
      exact h
  unfold Edges.score
  rw [eq, integral_map (m _).aemeasurable hf.continuous.aestronglyMeasurable]

private lemma noExtra (hp : Predicts x y X u) {U : Set D} (hu : Avoids x y X u U)
    {r : ℝ} (hr : 1 < r) {v} (hv : Tracks x y X u (B r) v) :
    (X.S x y u).restrict U = ((B r).S x y v).restrict U := by
  refine S.no_excess hr hv hp hu.1 fun K k s => ?_
  have b : MassBound (p x y) K :=
    massBound k fun d hd e => hu.2 ⟨d,S.ker e⟩ (S.fuses e) (s hd)
  exact b.imp fun _ ⟨a,h⟩ => ⟨a,fun r hr v hv => h ⟨r,hr,v,hv⟩⟩

private lemma diag (i : Index x y X B u) {K : Set D} (k : IsCompact K) (s : K ⊆ {1}ᶜ) :
    p x x i K = lam K := by
  rw [path, (S.good _ i.gt).self, S.hx, addresses_self, ENNReal.ofReal_one,one_smul,
    Measure.restrict_apply k.measurableSet, inter_eq_self_of_subset_left s]

private lemma laws : FusionLaws x y X B := by
  refine ⟨fun _ hr => S.track hr,fun u => ?_⟩
  obtain ⟨d,e⟩ := S.singular (u:=u)
  refine ⟨⟨d,S.ker e⟩, S.fuses e, fun hp _ hu _ hr _ hv =>
    ⟨S.extra_le hr hv hp,S.noExtra hp hu hr hv⟩, ?_⟩
  intro hp U hu K k sub
  constructor
  · have t := S.tri (u:=u) x y x
    rw [addresses_univ z S.ne,addresses_univ z S.ne.symm, addresses_self] at t
    have id : K * {d} * {d⁻¹} = K := by
      rw [mul_assoc, singleton_mul_singleton, mul_inv_cancel]
      exact mul_one K
    simpa only [id] using (S.rev e).mul t univ_mem (k.mul isCompact_singleton)
      (subset_univ _) isClosed_singleton.isOpen_compl subset_rfl
      (show K * {d} * {d⁻¹} ⊆ {1}ᶜ by rwa [id])
      (fun i => S.extra_le i.gt i.tracks hp _) locFin_lam
      (fun i _ c s => (S.diag i c s).le)
  · intro incl
    have t := S.tri (u:=u) x x y
    rw [addresses_univ z S.ne, addresses_self] at t
    refine e.mul t univ_mem k sub hu.1 (subset_univ _) incl
      (fun i => (S.diag i k sub).ge) ((S.tie.local_finite S.ne _).loc.mono (subset_univ _))
      (fun i T c s => ?_)
    have eq := congrArg (fun m : Measure D => m T) (S.noExtra hp hu i.gt i.tracks)
    simp only [Measure.restrict_apply c.measurableSet, inter_eq_self_of_subset_left s] at eq
    exact eq.ge

end Sweep

public theorem fusionTheorem : FusionTheorem := by
  intro D _ _ _ _ _ I z x y X B S
  exact S.laws

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
