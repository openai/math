module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Pad
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.GeoTransversalPi
import OAI.NumberTheory.Langlands.Clip
import Mathlib.MeasureTheory.Group.Prod

/-!
# The landings admit tight budgets

The exact transversal in the ordinary case already gives a folio of
pads. Joint labels are only available in the domain of offsets, so
we proceed relative to the *left* transversal; see `clip`.
-/

noncomputable section

open MeasureTheory Filter Set Topology MulOpposite

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Topology.Langlands

open FieldSetup MGL Sampling Plaque

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D : Type} [Fintype I]

-- Shortcuts for typeclass search on quotient and offset groups
variable {n : ℕ}

local instance (priority := high) : LocallyCompactSpace (AutoSpace n F) := inferInstance
local instance (priority := high) : LocallyCompactSpace (Offset n F) := inferInstance
local instance (priority := high) : SecondCountableTopology (AutoSpace n F) := inferInstance
local instance (priority := high) : SecondCountableTopology (Offset n F) := inferInstance
local instance (priority := high) [HaveLocale] [NeZero n] : BorelSpace (AutoSpace n F) := inferInstance
local instance (priority := high) : BorelSpace (Offset n F) := inferInstance
local instance (priority := high) [HaveLocale] [NeZero n] : T2Space (AutoSpace n F) := inferInstance
local instance (priority := high) : T2Space (Offset n F) := inferInstance


variable [HaveLocale]

lemma ordinary_tame (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I] :
    letI := (l.setting I).action
    (ordinary l I).Tame (fun r : PlaqueRoot (l.setting I).plaques =>
      (l.geometry.pi I).μ.real r.S / (l.geometry.pi I).vol.real ↑r.K) := by
  let := l.action
  let := piAction l.J (AutoSpace S.n F) I
  let G := l.geometry.pi I
  have ok : G.OK := l.geometry_OK.pi I
  apply Landing.Served.tame
  intro tests ht r
  change PlaqueRoot G.plaques at r
  have hK : IsCO r.K := ⟨r.compactK,r.openK⟩
  have hs := (ok.matches.large _).mp r.large
  obtain ⟨a,ha,-,dis,lf,eq⟩ := ok.countable_tubes hK hs r.fixed (fun _ => univ) (fun _ => univ_mem)
  refine ⟨fun n => ⟨(a n).base,(a n).mask,
    fun x d => x ∈ (a n).mask ∧ G.Blur d (G.shift (a n).base x)⟩,fun n => ?_,?_,?_⟩
  · constructor
    · rintro x d ⟨hx,v,hv⟩
      have hm : G.shift (a n).base x ∈ r.S := eq.subset
        ((subset_iUnion _ n) (ok.trace_subset _ _ ⟨x,hx,rfl⟩))
      change I → l.geometry.V at v
      exact ⟨(hs.mem_blur d v).mp (hv.symm ▸ hm),trivial,fun i => ⟨v i,congrFun hv i⟩⟩
    · exact fun hx => ⟨_,⟨hx,ok.blur_equivalence.refl _⟩,rfl⟩
    · intro t h
      have ht' := (ok.matches.large _).mp (ht t h)
      filter_upwards [ok.ae_plateau hK ht' (a n).base] with x hx
      refine ⟨_,hx.mono fun y hy d hd => Iff.trans ?_ hy⟩
      obtain ⟨_,v,hv⟩ := hd
      rw [← hv]
      exact (ht'.mem_blur d v).symm
  · let := ok.prob
    intro s
    change ∑ n ∈ s, (a n).area ≤ G.μ.real r.S / _
    rw [← Finset.sum_attach, Finset.attach_eq_univ,
      ok.union_area hK (fun i : s => a i) (fun _ => ha _) (fun _ _ h =>
        dis (Subtype.val_injective.ne h))]
    exact div_le_div_of_nonneg_right (measureReal_mono (iUnion_subset fun i =>
      (subset_iUnion _ i.val).trans eq.subset)) (ok.vol_pos hK).le
  · rintro t ⟨_,C,hC,h⟩
    refine ⟨(lf.finite_nonempty_inter_compact hC).toFinset,?_⟩
    rintro d ⟨hd,hs⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (eq.symm.subset hs)
    obtain ⟨j,hj,_,⟨x,hx,rfl⟩,hb⟩ := (ok.tube_iff_blur _ _).mp hn
    exact ⟨j,hj,n,(Finite.mem_toFinset _).mpr ⟨d,hn,h hd⟩,x,hx,hx,hb⟩

local notation "U" => Unit
local notation "B" => Bool × Unit
local notation "H" => Offset S.n F

def splitPair : (B → H) ≃ₜ (U → H) × (U → H) where
  toFun x := (fun i => x (false,i), fun i => x (true,i))
  invFun y j := (if j.1 then y.2 else y.1) j.2
  left_inv x := by ext ⟨(_|_),_⟩ <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun ⟨b,_⟩ => by cases b <;> simp <;> fun_prop

def pair : (B → H) ≃ₜ (U → H) × (U → H) :=
  splitPair.trans (Homeomorph.shearMulRight _).symm

lemma pair_mp (l : S.Scope p) :
    MeasurePreserving pair (l.geometry.pi B).ν
      ((l.geometry.pi U).ν.prod (l.geometry.pi U).ν) := by
  let := l.action
  let := l.geometry_OK.isHaarMeasure
  let := piAction l.J (AutoSpace S.n F) U
  let := (l.geometry_OK.pi U).isHaarMeasure
  have h := measurePreserving_piCongrLeft (fun _ : B => l.geometry.ν)
    (Equiv.boolProdEquivSum U).symm
  exact (measurePreserving_prod_inv_mul (l.geometry.pi U).ν _).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ : U ⊕ U => l.geometry.ν)).comp (h.symm _))

variable {Ω : Set (Offset S.n F)} (k : Jordan l.geometry.ν)
local notation "G" => l.geometry.pi U

lemma back (d : U → AutoSpace S.n F) (x : B → H) :
    (G).shift ((G).shift d (pair x).1) (pair x).2 = (G).shift d (fun i => x (true,i)) := by
  let := l.action
  let := piAction l.J (AutoSpace S.n F) U
  rw [(l.geometry_OK.pi U).shift_shift]
  exact congrArg _ (mul_inv_cancel_left ..)

lemma joint_pad {K : Subgroup (U → l.J)} (hK : IsCO K) (hk : ↑k ⊆ Ω)
    (a : (G).Foot) {tests : Finset (Set (l.Imprint Ω))} {s : Set (l.Imprint Ω)} :
    letI := (l.setting U).action
    (G).Ticket s → (∀ t ∈ tests, (G).Ticket t) →
    ∃ p : Pad (ticketed l Ω k),
      p.Fits s tests ∧
      (l.geometry.pi B).ν.real p.stamp = ((G).ν.prod (G).ν).real ((G).clip a k.functionUnit s) ∧
      ∀ z ∈ s, z.g () ∈ k → ∀ d ∈ a.trace, (G).Blur z.left d → ∃ x ∈ p.stamp, p.takes x z := by
  let := l.action
  let := (l.setting U).action
  have ok := l.geometry_OK.pi U
  intro hs ht
  let cut t := (G).clip a k.functionUnit (t : Set (l.Imprint Ω))
  have good t (h : (G).Ticket t) :
      IsJordan (l.geometry.pi B).ν (pair ⁻¹' cut t) := by
    have c := ok.clip_isJordan hK h (k := k.functionUnit) (fun _ hx => hk hx) a
    refine ⟨c.1.preimage pair.continuous (pair_mp l).quasiMeasurePreserving, ?_⟩
    rw [← pair.preimage_closure,pair.isCompact_preimage]
    exact c.compact
  let takes x (z : l.Imprint Ω) := pair x ∈ cut s ∧ z.g = (pair x).2 ∧
    (G).Blur z.left ((G).shift a.base (pair x).1)
  refine ⟨⟨(fun j => a.base j.2),⟨_,good s hs⟩,takes⟩,⟨?_,?_,?_⟩,
    congrArg _ ((pair_mp l).measure_preimage (ok.clip_isJordan hK hs (k := k.functionUnit)
      (fun _ hx => hk hx) a).measurableSet.nullMeasurableSet),?_⟩
  · rintro x z ⟨hx,hg,hb⟩
    refine ⟨(ok.clip_iff hs hx.1 hx.2.1 hg hb).mp hx, ?_, ?_⟩
    · change z.g () ∈ k
      rw [hg]; exact hx.2.1
    obtain ⟨v,hv⟩ := hb
    change U → l.geometry.V at v
    rintro ⟨(_|_),i⟩
    · exact ⟨v i,congrFun hv i⟩
    · have : (G).blur z.right v = (G).shift a.base (fun i => x (true,i)) := by
        erw [Geo.Track.right,ok.blur_shift,hv,hg,back]
      exact ⟨v i,congrFun this i⟩
  · intro x hx
    change pair x ∈ cut s at hx
    refine ⟨⟨(G).shift a.base (pair x).1,(pair x).2,hk hx.2.1⟩,⟨hx,rfl,ok.blur_equivalence.refl _⟩,?_⟩
    apply funext; rintro ⟨(_|_),i⟩
    · rfl
    · exact congrFun (back (l := l) a.base x) i
  · intro t tt
    filter_upwards [(good t (ht t tt)).1.ae_plateau] with x hx
    refine ⟨pair x ∈ cut t,hx.mono ?_⟩
    rintro y hy z ⟨hy',hg,hb⟩
    exact (ok.clip_iff (ht t tt) hy'.1 hy'.2.1 hg hb).symm.trans hy
  · rintro z hz hzk _ ⟨u,hu,rfl⟩ hb
    refine ⟨pair.symm (u,z.g),?_⟩
    change pair _ ∈ cut s ∧ pair _ ∈ cut s ∧ _ ∧ _
    rw [pair.apply_symm_apply]
    have c : (u,z.g) ∈ cut s := (ok.clip_iff hs (x := (u,z.g)) (k := k.functionUnit)
      (z := z) hu hzk rfl hb).mpr hz
    exact ⟨c,c,rfl,hb⟩

lemma ticketed_tame (h : Ω.Nonempty) (hk : ↑k ⊆ Ω) :
    letI := (l.imprint h).action
    (ticketed l Ω k).Tame (fun r : PlaqueRoot (l.imprint h).plaques =>
      l.fare k r.S / (l.geometry.pi Unit).vol.real ↑r.K) := by
  let := l.action
  let := piAction l.J (AutoSpace S.n F) U
  have ok := l.geometry_OK.pi U
  have h' : ((fun x : U → H => x ()) ⁻¹' Ω).Nonempty := h.imp' (fun x _ => x) (fun _ h => h)
  apply Landing.Served.tame
  intro tests ht r
  change PlaqueRoot ((G).tracks h') at r
  have hK : IsCO r.K := ⟨r.compactK,r.openK⟩
  have hs := ((ok.goodTracks h').large _).mp r.large
  obtain ⟨a,ha,-,dis,lf,eq⟩ := ok.countable_tubes hK .univ (fun _ _ => rfl)
    (fun _ => univ) (fun _ => univ_mem)
  choose pad fits mass get using fun n => joint_pad k hK hk (a n) (tests := tests) hs
    (fun t tt => ((ok.goodTracks h').large _).mp (ht t tt))
  refine ⟨pad,fits,fun q => le_trans (Finset.sum_le_sum fun i _ => (mass i).le)
    (ok.sum_clip_le hK hs r.fixed (fun _ hx => hk hx) ha dis q),?_⟩
  rintro t ⟨supp,C,hC,bdd⟩
  have hL := hC.image (f := fun x i => x (false,i)) (by fun_prop)
  refine ⟨(lf.finite_nonempty_inter_compact hL).toFinset, ?_⟩
  rintro z ⟨hz,hzs⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (eq.symm.subset (mem_univ z.left))
  obtain ⟨j,hj,d,hd,hb⟩ := (ok.tube_iff_blur _ _).mp hn
  exact ⟨j,hj,n,(Finite.mem_toFinset _).mpr ⟨_,hn,_,bdd hz,rfl⟩,
    get n _ ((r.fixed j hj).symm.subset hzs) (@supp z hz) d hd hb⟩

public theorem haveLandings : HaveLandings where
  ordinary_tame := ordinary_tame
  ticketed_tame _ _ h k := ticketed_tame k h

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
