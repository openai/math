/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair
public import OAI.NumberTheory.RankCircuits.HX.DimPi

/-!
# Hyperproducts of flags
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace NSA.Grain
variable {G : Scale} {κ : HX.Sig G} {I : Obj.{0}} [G.Small I]

@[internal] def gatherPoints (s : I → Grain G) : HFinset ℝˢ :=
  have := G.small_hFinite I
  ★[u := HFinset.univ I,f := opack (fun i => (s i).points)](u.biUnion f)

theorem mem_gatherPoints {s : I → Grain G} (l : Legal s) {x : ℝˢ} :
    x ∈ gatherPoints s ↔ ∃ i, x ∈ s i := by
  let f := opack fun i => (s i).points
  have e : ∀ i, f i = (s i).points := fun i => opack_apply (by legal) i
  change _ ↔ ∃ i, x ∈ (s i).points
  simp only [← e]
  have := G.small_hFinite I
  standardize; simp

theorem gatherLight {s : I → Grain G} (l : Legal s) : G.Light (gatherPoints s) := by
  have := G.small_hFinite I
  let f := opack fun i => (s i).points
  have e : ∀ i, f i = (s i).points := fun i => opack_apply (by legal) i
  constructor
  have m : G.Mod (hsum fun i => HFinset.card (f i)) := by
    exact heval_mod.{0} _ (by legal) (fun i _ => by rw [e]; exact (s i).light.1)
  have k : (HFinset.card (gatherPoints s) : ℝˢ) ≤ hsum (fun i => HFinset.card (f i)) := by
    standardize
    rw [FMeasure.eval_count]
    exact_mod_cast Finset.card_biUnion_le
  rtrop

def gather (s : I → Grain G) (l : Legal s := by legal) : Grain G :=
  have := gatherLight l
  ⟨gatherPoints s ∪ {0}, inferInstance,
    ⟨0,HFinset.mem_union.mpr (.inr (by simp))⟩,
    fun {x} h => by
      rcases HFinset.mem_union.mp h with h|h
      · obtain ⟨i,k⟩ := (mem_gatherPoints l).mp h
        exact (s i).mod k
      · rw [HFinset.mem_singleton.mp h]; exact G.mod_zero⟩

@[legal] theorem legal_gather : Legal (@gather G) := by unfold gather; legal

theorem subset_gather (s : I → Grain G) (i : I) (l : Legal s := by legal) :
    s i ⊆ gather s l :=
  fun _ h => HFinset.mem_union.mpr (.inl ((mem_gatherPoints l).mpr ⟨i,h⟩))

end NSA.Grain
namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}

theorem shared {x : ∀ i, (A i).Flag} (l : Legal x) :
    ∃ s, ∀ i, (x i).On s :=
  let ⟨s,ls,h⟩ := grains l
  ⟨_,fun i => (h i).mono (Grain.subset_gather s i)⟩

theorem grained_pi {x : ∀ i, (A i).Flag} {s : Grain G} (h : ∀ i, (x i).On s)
    (l : Legal A) (lx : Legal x) :
    Grained (fun t => Sub.pi (fun i => (x i).cut t)) s where
  le k := Sub.pi_mono (fun i => (h i).le k)
  full k := by rw [funext fun i => (h i).full k,Sub.pi_top]
  empty k := by rw [funext fun i => (h i).empty k,Sub.pi_bot]

def pi (x : ∀ i, (A i).Flag) (l : Legal A := by legal) (lx : Legal x := by legal) :
    (Πₕ i, A i).Flag where
  cut t := Sub.pi fun i => (x i).cut t
  legal := by legal
  support := let ⟨_,h⟩ := shared lx; ⟨_,grained_pi h l lx⟩

variable {x y : ∀ i, (A i).Flag} {l : Legal A} {lx : Legal x} {ly : Legal y}

@[simp] theorem cut_pi (t) : (pi x l lx).cut t = Sub.pi fun i => (x i).cut t := rfl

theorem on_pi {s} (h : ∀ i, (x i).On s) : (pi x l lx).On s := grained_pi h l lx

theorem within_pi {a b} (h : ∀ i, (x i).Within a b) : (pi x l lx).Within a b where
  low k := by rw [cut_pi,funext fun i => (h i).low k,Sub.pi_top]
  high k := by rw [cut_pi,funext fun i => (h i).high k,Sub.pi_bot]

@[legal] theorem legal_pi : Legal (@pi G κ C) := by
  legal_intro T J hJ d hd Y hY z hz l hl k hk
  obtain ⟨s,ls,r⟩ := select2 hJ.asLegal (fun t i s => (z t i).On s)
    (fun K _ t _ i _ => grains (x := fun j => z (t j) (i j)) (by legal))
  have ps := plot_iff_legal.mpr ls
  refine plot_of (fun t => Grain.gather (s t) (ps.legal t)) (fun t => ?_) ?_
  · exact on_pi fun i => (r t i).mono (Grain.subset_gather _ i (ps.legal t))
  · simp only [show ∀ t, (pi (z t) (l t) (k t)).cut = fun u =>
      Sub.pi fun i => (z t i).cut u from fun _ => rfl]
    legal

theorem over_pi : (pi x l lx).over (pi y l ly) = Scale.sum fun i => (x i).over (y i) := by
  layer t
  simp (disch := licit) [Sub.leak_pi]

theorem lift_pi (h : (Obj.pi A).Sub → G.R) (f : ∀ i, (A i).Sub → G.R)
    (e : ∀ u : ∀ i, (A i).Sub, Legal u → h (Sub.pi u) = Scale.sum (fun i => f i (u i)))
    (lh : Legal h := by legal) (lf : Legal f := by legal) :
    (pi x l lx).lift h = Scale.sum fun i => (x i).lift (f i) := by
  layer t
  simp only [cut_pi,cut_zero]
  rw [reval_sub.{0}, e _ (by legal)]
  · split
    · rw [← Sub.pi_top l,e _ (by legal)]
    · rw [← Sub.pi_bot (A:=A),e _ (by legal)]
  all_goals legal

theorem tr_pi : (pi x l lx).tr = Scale.sum fun i => (x i).tr :=
  lift_pi _ _ fun u _ => Sub.dim_pi u

theorem moment_pi (u : ∀ i, (A i).Sub) (lu : Legal u := by legal) :
    (pi x l lx).moment (Sub.pi u) = Scale.sum fun i => (x i).moment (u i) := by
  unfold moment
  refine lift_pi _ _ fun w _ => ?_
  rw [← Sub.pi_inf (U := u) (V := w)]
  exact Sub.dim_pi (fun i => u i ⊓ w i)

theorem pair_pi : (pi x l lx).pair (pi y l ly) = Scale.sum fun i => (x i).pair (y i) := by
  unfold pair
  exact lift_pi _ _ fun u h => moment_pi u h

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
