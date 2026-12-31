module

public import OAI.NumberTheory.Langlands.InkLaw
public import OAI.NumberTheory.Langlands.Law.PointPort
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.Law.Ink.Basic

/-!
# Reflection of Ink via law lifters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Ink

open CategoryTheory.Langlands

open scoped Ac

variable {A C D K : Ac.{0}} {ι : Type} [Fintype ι]

section Gauge

variable {Y : A} (k : Ink ι Y)

/-- Both Ink discrepancies as one continuous gauge of a port value. -/
def gauge (v : PortVal A (Option ι)) : ℝ :=
  max |v.rk ⟨Y,Y,k.b⟩ - v.rk (.hub k.e)|
      |v.rk ⟨Y,Y,k.d⟩ - v.rk (.hub (aid Y))|

omit [Fintype ι] in
theorem continuous_gauge : Continuous k.gauge :=
  ((PortVal.cont_rk _).sub (PortVal.cont_rk _)).abs.max
    ((PortVal.cont_rk _).sub (PortVal.cont_rk _)).abs

omit [Fintype ι] in
private theorem hub_map (j : AF A C) {B : A} (f : Mor Y B) :
    (Fmt.hub f).map j = Fmt.hub (ι := ι) (j.map f) :=
  congrArg (Fmt.mk (j Y) (j B)) (funext fun
    | none => rfl
    | some _ => j.map_zero ..)

omit [Fintype ι] in
theorem gauge_restrict (v : PortVal C (Option ι)) (j : AF A C) :
    k.gauge (v.restrict j) = (k.map j).gauge v := by
  unfold gauge
  have h (p) : (v.restrict j).rk p = v.rk (p.map j) := rfl
  simp_rw [h, hub_map, AF.map_aid, funext (k.d_map j)]
  rfl

variable [Abel C] [Measured C]

theorem gauge_le_iff (S : BiAF C A C) {X : C} (x : ι → Mor X X) (ε : ℝ) :
    k.gauge ((Fmt.pointed x).portVal S) ≤ ε ↔ k.Near S x ε := by
  unfold gauge
  have h (f : Mor Y Y) :
      ((Fmt.pointed x).portVal S).rk (.hub f) = (len C).rk (S.map (aid X) f) :=
    congrArg (len C).rk (Fmt.pair_hub S (Fmt.pointed x) f)
  rw [h,h,S.map_aid,Length.rk_aid, max_le_iff]
  rfl

theorem holds_of_gauge (S : BiAF C A C) {X : C} (x : ι → Mor X X) :
    k.gauge ((Fmt.pointed x).portVal S) ≤ 0 ↔ k.Holds S x := by
  rw [gauge_le_iff, near_zero]

end Gauge

section

variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A] [AllLengths A]
variable {κ : Type} [Fintype κ] {Y : κ → A} {k : ∀ t, Ink ι (Y t)}

open Filter Topology in
theorem soluble_of_point (h : SplitsAfter A) {v : PortVal A (Option ι)}
    (hv : v.Admissible) (hp : v.IsPoint) (hg : ∀ t, (k t).gauge v ≤ 0) :
    Soluble (tensorBi A) k := by
  intro ε hε
  have he : ∀ᶠ u in 𝓝 v, ∀ t, (k t).gauge u < ε :=
    eventually_all.mpr fun t => ((k t).continuous_gauge.tendsto v).eventually
      (gt_mem_nhds ((hg t).trans_lt hε))
  obtain ⟨_, ⟨X,x,hX,rfl⟩, hb⟩ :=
    ((mem_closure_iff_frequently.mp (hv.unit h hp)).and_eventually he).exists
  exact ⟨X,x,hX,fun t => (gauge_le_iff ..).mp (hb t).le⟩

theorem soluble_of_realizable [PortCriterion] [Abel C] [Measured C] (h : SplitsAfter A)
    {S : ActionA C A} (hs : S.IsRealizable)
    {X : C} (x : ι → Mor X X) (hm : len C X = 1) (hx : ∀ t, (k t).Holds S.toBiAF x) :
    Soluble (tensorBi A) k :=
  soluble_of_point h (admissible_of_realizable hs (.pointed x))
    (PortVal.isPoint_port S x hm) (fun t => (holds_of_gauge ..).mpr (hx t))

end

/-! ## Formal solution -/

variable {Y : A} {k : Ink ι Y}

/-- Equational version of a solution. -/
def Sat (k : Ink ι Y) (S : BiAF C A C) {X : C} (x : ι → Mor X X) : Prop :=
  Pass (k.B S x) (k.E S X)

-- `Pass.reflect` there requests reflection on all isos. We need only endo isos.
theorem Pass.liftEnd {X : C} {b e : Mor X X}
    (F : AF C D) (hf : F.Faithful)
    (hr : ∀ (m : Mor X X), (F.map m).IsIso → m.IsIso)
    (p : Pass (F.map b) (F.map e)) : Pass b e := by
  unfold Pass at p
  have h : row (F.map b) (F.map e) = F.map (row b e) := by simp [row]
  rw [h] at p
  obtain ⟨u,hz⟩ := p
  have hi := hr _ u
  have hinv : u.iso.inv = F.map hi.iso.inv := by
    apply u.cancel_left.mp
    rw [← F.map_seq, show row b e ≫ₐ _ = aid _ from hi.iso.hom_inv, F.map_aid]
    exact u.iso.hom_inv
  refine ⟨hi, hf ?_⟩
  rw [F.map_zero, F.map_seq, F.map_seq, F.map_sub, F.map_aid, ← hinv, hz]


variable {S : BiAF C A C} {T : BiAF D A D} [Abel D] [Measured D]

private theorem pass_move (F : AF C D)
    (e : BiAI (T.pre F (AF.id A)) (S.post F)) {X : C} (x : ι → Mor X X) :
    k.Holds T (fun i => F.map (x i)) ↔ Pass (F.map (k.B S x)) (F.map (k.E S X)) := by
  rw [holds_iff_pass]
  let i : IsoA (T (F X) Y) (F (S X Y)) := e.app X Y
  have hb : k.B T (fun j => F.map (x j)) ≫ₐ i.hom = i.hom ≫ₐ F.map (k.B S x) := by
    let q : Fmt A (Option ι) := ⟨Y,Y,k.b⟩
    have hu := Fmt.pair_biAI e (Fmt.pointed x) q
    rw [← Fmt.map_pair] at hu
    have he : k.B T (fun j => F.map (x j)) =
        Fmt.pair (T.pre F (AF.id _)) (Fmt.pointed x) q :=
      Finset.sum_congr rfl fun j _ => congrArg (fun f => T.map f (k.b j)) (adjoin_map ..)
    rw [he]
    exact hu
  have he : k.E T (F X) ≫ₐ i.hom = i.hom ≫ₐ F.map (k.E S X) := by
    unfold E; rw [← F.map_aid]; exact e.natural _ _
  exact ⟨fun h => h.epi i.hom_epic hb he, fun h => h.mono i.hom_monic hb he⟩

theorem Sat.mapHolds {X : C} {x : ι → Mor X X} (h : k.Sat S x)
    (F : AF C D) (e : BiAI (T.pre F (AF.id A)) (S.post F)) :
    k.Holds T (fun i => F.map (x i)) :=
  (pass_move F e x).mpr (Pass.map h F)

variable [Tensor A] [Abel A] [Measured A]

section

/-- A law-admitting lift of a tuple, with conservative projection.

This property is used as a substitute for lifting a canonically defined
generated subcategory. Reflection is for endomorphism units only.
-/
def Liftable (T : BiAF D A D) {X : D} (x : ι → Mor X X) : Prop :=
  ∃ (C : Ac.{0}) (S : ActionA C A) (F : AF C D),
    Nonempty (BiAI (T.pre F (AF.id A)) (S.toBiAF.post F)) ∧
    F.Faithful ∧
    (∀ {Z} (f : Mor Z Z), (F.map f).IsIso → f.IsIso) ∧
    ∃ (L : TLaw C A), Compatible S L ∧
      ∃ (Z : C) (z : ι → Mor Z Z), L.mass Z = 1 ∧ ((Fmt.pointed z).map F = Fmt.pointed x)

end

variable [TensorMeasured A] [AllLengths A] [EnvelopeAPI] [PortCriterion]

theorem reflects_of_liftable (h : SplitsAfter A) (T : BiAF D A D) (X : D)
    (hl : ∀ {ι : Type} [Fintype ι] (x : ι → Mor X X), Liftable T x) :
    Reflects T X := by
  intro ι κ _ _ Y k x hx
  obtain ⟨C,S,F,⟨e⟩,hf,hr,L,hL,Z,z,hm,hz⟩ := hl x
  obtain ⟨K,_,_,R,i,hi,_⟩ := hL.envelope
  refine soluble_of_realizable h hi.realizable (fun j => i.map (z j))
    ((hi.mass Z).trans hm) fun t => ?_
  have hs : (k t).Sat S.toBiAF z := by
    refine Pass.liftEnd F hf hr ((pass_move F e z).mp ((holds_of_gauge ..).mp ?_))
    rw [Fmt.pointed_map,hz]
    exact (holds_of_gauge ..).mpr (hx t)
  exact hs.mapHolds i.toAF ⟨i.move,i.natural⟩

end OAI.NumberTheory.Langlands.Law.Ink
