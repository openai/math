module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.PortBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Jar
import all OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Bell
import all OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Guard

/-!
# Generating through port bases: proof

Like the ringing proof in `Bell` (using the same `call` lemma), but
without brightness assumption or CM targets.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor MGL Set Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

variable [HaveLocale]

section

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

private lemma atPort (b : Banner l a) {Ω Λ : Plaque S} {A : Portico S → Prop}
    (base : PortBasis Ω A) (sub : Λ ≤ Ω)
    {G : Finset (Subgroup l.J)} (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    (d : AutoSpace S.n F) {g : Offset S.n F} (hg : g ∈ interior (Λ : Set (Offset S.n F))) :
    ∃ p, A p ∧ p.d = d ∧
      IsCompact (p.U : Set (Offset S.n F)) ∧ IsCompact (p.V : Set (Offset S.n F)) ∧
      1 ∈ interior (p.U : Set (Offset S.n F)) ∧ g ∈ interior (p.V : Set _) ∧
      b.Reads p ∧ p.Inside Λ ∧ (∀ K ∈ G, Portico.Clear l K p) := by
  have hc : IsCompact ({d} : Set _) := isCompact_singleton
  obtain ⟨u,hu,clear⟩ := Anchor.injective hG hc 1
  obtain ⟨v,hv,clear'⟩ := Anchor.injective hG hc g
  obtain ⟨q,rd,inc,rfl,i,j,s,t⟩ :=
    footprint b d Λ hg u v
      (mem_interior_iff_mem_nhds.mpr hu) (mem_interior_iff_mem_nhds.mpr hv)
  obtain ⟨p,h,e,left,right,n,n',s',t'⟩ := base q.d g (interior_mono sub hg)
    _ (mem_interior_iff_mem_nhds.mp i) _ (mem_interior_iff_mem_nhds.mp j)
  have qp : p ≤ q := ⟨e,s',t'⟩
  exact ⟨p,h,e,left,right,mem_interior_iff_mem_nhds.mpr n,mem_interior_iff_mem_nhds.mpr n',
    rd.sub qp,inc.sub qp,fun K hK =>
      ⟨clear K hK p.d e _ ((closure_mono s').trans s),
       clear' K hK p.d e _ ((closure_mono t').trans t)⟩⟩

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] [BT.AptAPI.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {n : Cradle l a} {μ ε : ℝ}
  {m : Manifest b n μ} {Ω : Plaque S}
  {G : Finset (Subgroup l.J)} {A : Portico S → Prop}
  {I : Type} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
  {P : Placard o b T s} {U : UFrame I}
  [U.CI]

private lemma receipts (p : Provision o l) (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    (base : PortBasis Ω A)
    (eq : P.Equipped U m) (inv : P.Invests U μ) (hε : 0 < ε) :
    ∀ᶠ Λ in Mask.tiny, Λ ≤ Ω → 0 < area Λ →
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → b.Plaint (venues T)),
      (∀ i, (d i).Good U Λ ∧ Fixed (d i) ∧ A (d i).port ∧
          ∀ K ∈ G, Portico.Clear l K (d i).port) ∧
      budget (μ-ε) Λ ≤ rk (Finset.univ.sup fun i => P.coupon U (d i)) ∧
      ∀ W, Tendsto W U.f atTop →
        budget (μ-ε) Λ ≤ rk (Finset.univ.sup fun i => P.couponW U W (d i)) := by
  let mode : Mode (bed n) := ⟨_, m.pos, none, by simp⟩
  filter_upwards [jars p m mode hε] with Λ hj sub pos
  obtain ⟨J⟩ := hj pos
  let r := J.rope.sketch
  have time : b.Timed mode r.H U (venues T) := by
    filter_upwards [Placard.Equipped.synch eq] with i hi
    exact ⟨hi, by simp [mode]⟩
  let good (s : b.Stall (venues T)) :=
    s.Valid U ∧ s.port.Inside Λ ∧
    (∀ q, Fixed (s.plaint (qfare q))) ∧ A s.port ∧
    (∀ K ∈ G, Portico.Clear l K s.port)
  obtain ⟨ι,ft,c,h,guard⟩ := call r (S.levels.isCompact (J.rope.tier J.k))
    J.Λ.isJordan.compact time good (by
      intro t ht d g hg
      obtain ⟨f,h,rfl,l₁,l₂,i,j,read,inc,clear⟩ := atPort b base sub hG d (J.inside hg)
      let s : b.Stall (venues T) := ⟨f,fun _ => some (t _)⟩
      have reaches : s.Reaches U r.H t :=
        Eventually.of_forall fun _ => ⟨_,rfl,Tags.String.Synch.refl _⟩
      have near := (r.good t ht).nears r.pos r.margin m.bower.root time reaches
      exact ⟨s, ⟨⟨read,near⟩,inc,
        fun q => ⟨⟨t,fun _ => rfl⟩,l₁,l₂,q,rfl⟩,h,clear⟩,reaches,rfl,i,j⟩)
  have open_ : J.Open U c :=
    ⟨time, fun i => (h i).1, guard.mono (Subset.refl _) subset_closure⟩
  obtain ⟨ok,bound,width⟩ := J.collected eq inv open_ (fun i => (h i).2.1)
  exact ⟨_, inferInstance, J.pay c, fun i =>
    ⟨ok i,(h i.1).2.2.1 i.2,(h i.1).2.2.2⟩,bound,width⟩

public theorem Provision.fineGeneration (p : Provision o l) : FineGeneration o l := by
  intro a b I T s P U _ n μ cred inv G hG Ω A base
  obtain ⟨m,eq⟩ := (P.credentials_iff U).mp cred
  constructor
  · intro k pay
    apply le_of_floor (Placard.split p.shine cred.across inv)
    intro ε he
    filter_upwards [receipts p hG base eq inv he] with Λ h sub
    rcases (show 0 ≤ area Λ from MeasureTheory.measureReal_nonneg).eq_or_lt with e|e
    · rw [budget, ← e, mul_zero]
      exact tariff_nonneg _
    obtain ⟨ι,_,d,ok,bound,_⟩ := h sub e
    exact bound.trans (rk_mono (Finset.sup_le fun i _ => by
      obtain ⟨g,f,p,c⟩ := ok i
      exact le_inf (inv.upper g) (pay _ (g.mono sub) f p c)))
  · intro W hw k pay
    have dep := inv.deploys (hw.eventually (eventually_gt_atTop 0))
    apply le_of_floor (Placard.splitW p.shine cred.across inv
      ⟨1,one_pos,hw.eventually (eventually_ge_atTop _)⟩)
    intro ε he
    filter_upwards [receipts p hG base eq inv he] with Λ h sub
    rcases (show 0 ≤ area Λ from MeasureTheory.measureReal_nonneg).eq_or_lt with e|e
    · rw [budget, ← e, mul_zero]
      exact tariff_nonneg _
    obtain ⟨ι,_,d,ok,_,width⟩ := h sub e
    exact (width W hw).trans (rk_mono (Finset.sup_le fun i _ => by
      obtain ⟨g,f,p,c⟩ := ok i
      exact le_inf (dep.upper g) (pay _ (g.mono sub) f p c)))

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
