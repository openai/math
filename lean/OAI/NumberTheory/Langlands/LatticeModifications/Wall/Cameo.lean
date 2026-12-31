module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
import OAI.NumberTheory.Langlands.AG.Affine

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Clasp

open Space Shape MulOpposite
variable {c : Clasp S} {D : Setting R} {O : Screen D S}

/-- Finite patterns for reachable screens: at any fixed inspector compatible
with the branch, readings factor, *up to a global shift* in U, through the
same finite plaque partition. No compactness assumption on U. -/
def Cameo (c : Clasp S) (O : Screen D S) : Prop :=
  ∃ (α : Type) (k : D.Stone → α), IsLocallyConstant k ∧
    ∀ (P : Prism R.k) (i : Inspector S P.R) (z), c.rel P i z →
      ∃ j ∈ c.U, ∀ d d', k (op j • d) = k (op j • d') →
        O.reading.pick i d = O.reading.pick i d'

lemma Bow.cameo (h : c.Bow) [Gutters R] (aff : IsAffine (S.atlas ⊤))
    (diag : OpenImm (diagonal O.spBase)) : c.Cameo O := by
  let t := S.forget (le_top : (c.l : ℕ∞) ≤ ⊤)
  let X := pb t c.f
  obtain ⟨A,⟨e⟩⟩ : IsAffine X := (h.branch.finiteMap.affine.pb_fst t).isAffine aff
  let y := e.hom.app (𝟙 A)
  obtain ⟨B,_,φ,q,u,hu,r⟩ := h.cover y.1.1 y.1.2 y.2
  refine ⟨_,O.reading.pick u,O.reading.scan.rainLC u, fun P i z hr => ?_⟩
  let x : X P.R := ⟨(i.x,z),h.low hr⟩
  let β : A ⟶ P.R := e.inv.app x
  have eqy : X.map β y = x := by
    have m := e.hom.naturality β (𝟙 A)
    rw [← m]
    change e.hom.app (𝟙 A ≫ β) = x
    rw [Category.id_comp]
    exact congrArg (fun f => Space.Hom.app f x) e.inv_hom_id
  obtain ⟨p,hp⟩ := q.surjective (primeMap β P.star)
  obtain ⟨Q,a,g,f,_⟩ := P.extends_prime β φ p hp.symm
  have eqx : X.map g (X.map φ y) = X.map a x := by rw [← eqy,← map_comp,← map_comp,f]
  have eq₁ := congrArg (fun u => u.1.1) eqx
  have eq₂ := congrArg (fun u => u.1.2) eqx
  change c.Z.map g (c.Z.map φ y.1.2) = c.Z.map a z at eq₂
  obtain ⟨j,hj⟩ := Gutters.ratio Q (i := i.map a) (j := u.map g) (by
    rw [Inspector.map_x,Inspector.map_x,hu]; exact eq₁.symm)
  refine ⟨j, h.ratio (r.rel Q g) (by rw [← hj,eq₂]; exact h.map hr a), ?_⟩
  intro d d' hd
  exact Clear.reflects_beam diag a (by rw [O.reading.base,O.reading.base]) (by
    rw [O.reading.map,O.reading.map,hj,O.reading.shift,O.reading.shift,
      ← O.reading.map,← O.reading.map,hd])

end Clasp
open MulOpposite
variable {D : Setting R} {U : Subgroup R.JAll}

structure PartialPlaque (D : Setting R) (U : Subgroup R.JAll) where
  s : Set D.Stone
  clop : IsClopen s
  fixed : ∀ j ∈ U, ∀ x, op j • x ∈ s ↔ x ∈ s

lemma Cohue.mem {d δ} (h : Cohue U d δ) (w : PartialPlaque D U) : d ∈ w.s ↔ δ ∈ w.s :=
  h _ w.clop w.fixed

lemma Cohue.shift {d δ : D.Stone} (h : Cohue U d δ) {j} (hj : j ∈ U) :
    Cohue U (op j • d) δ :=
  fun s hs g => (g j hj _).trans (h s hs g)

/-- Upper semicontinuity of compact fibers of the partial Stone projection. -/
lemma Cohue.guard (δ : D.Stone) (V : Set D.Stone) (h : IsOpen V)
    (g : ∀ d, Cohue U d δ → d ∈ V) :
    ∃ w : PartialPlaque D U, δ ∈ w.s ∧ w.s ⊆ V := by
  let I := {w : PartialPlaque D U // δ ∈ w.s}
  have sub : Vᶜ ⊆ ⋃ w : I, w.1.sᶜ := by
    intro d hd
    by_contra hh
    simp only [Set.mem_iUnion,Set.mem_compl_iff,not_exists,not_not] at hh
    apply hd
    refine g d fun s hs f => ⟨fun a => ?_, fun a => hh ⟨⟨s,hs,f⟩,a⟩⟩
    by_contra b
    exact hh ⟨⟨sᶜ,hs.compl,fun _ hj x => (f _ hj x).not⟩,b⟩ a
  obtain ⟨F,hF⟩ := h.isClosed_compl.isCompact.elim_finite_subcover
    _ (fun w : I => w.val.clop.compl.isOpen) sub
  let s := ⋂ w : F, w.1.1.s
  have clop : IsClopen s := isClopen_iInter_of_finite fun w : F => w.1.1.clop
  have fixed : ∀ j ∈ U, ∀ x, op j • x ∈ s ↔ x ∈ s := by
    simp only [s,Set.mem_iInter]
    exact fun _ hj _ => forall_congr' fun w => w.1.1.fixed _ hj _
  refine ⟨⟨s,clop,fixed⟩, Set.mem_iInter.mpr (fun w => w.1.2), fun x hx => ?_⟩
  by_contra b
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (hF b)
  obtain ⟨hw,v⟩ := Set.mem_iUnion.mp hw
  exact v (Set.mem_iInter.mp hx ⟨w,hw⟩)

namespace Clasp
open Space
variable {c : Clasp S} {O : Screen D S}

/-- `Rest d δ`: any chart reading at label d is attainable with partial label δ. -/
def Rest (c : Clasp S) (O : Screen D S) (d δ : D.Stone) : Prop :=
  ∀ (P : Prism R.k) {i z}, c.rel P i z →
    ∃ d', Cohue c.U d' δ ∧ O.reading.pick i d' = O.reading.pick i d

lemma Cameo.near (h : c.Cameo O) (δ) :
    ∃ w : PartialPlaque D c.U, δ ∈ w.s ∧ ∀ d ∈ w.s, c.Rest O d δ := by
  obtain ⟨α,k,lc,F⟩ := h
  obtain ⟨w,p,q⟩ := Cohue.guard δ _ (lc (k '' {d | Cohue c.U d δ}))
    (fun d hd => ⟨d,hd,rfl⟩)
  refine ⟨w,p, ?_⟩
  intro d hd P i z r
  obtain ⟨j,hj,k⟩ := F P i z r
  obtain ⟨e,he,g⟩ := q ((w.fixed j hj _).mpr hd)
  exact ⟨_, Cohue.shift he (c.U.inv_mem hj), k _ _ (by rw [MulOpposite.op_inv,smul_inv_smul]; exact g)⟩

lemma Cameo.rest (h : c.Cameo O) :
    ∃ (β : Type) (_ : Finite β) (k : D.Stone → β) (r : β → D.Stone),
      Coded c.U k ∧ ∀ d, c.Rest O d (r (k d)) := by
  classical
  choose w hw g using h.near
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun d => (w d).s)
    (fun d => (w d).clop.isOpen) (fun d _ => Set.mem_iUnion.mpr ⟨d,hw d⟩)
  have e (d) : ∃ i : F, d ∈ (w i).s := by
    obtain ⟨i,t⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ d))
    obtain ⟨hi,t⟩ := Set.mem_iUnion.mp t
    exact ⟨⟨i,hi⟩,t⟩
  let v (d) : {s : Set F // s.Nonempty} := ⟨{i | d ∈ (w i).s}, e d⟩
  have lc : IsLocallyConstant v := by
    refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun d => ?_
    have h : ∀ᶠ d' in nhds d, ∀ i : F, d' ∈ (w i).s ↔ d ∈ (w i).s := by
      refine Filter.eventually_all.mpr fun i => ?_
      by_cases p : d ∈ (w i).s
      · simpa [p] using (w i).clop.isOpen.eventually_mem p
      · simpa [p] using (w i).clop.compl.isOpen.eventually_mem p
    exact h.mono fun _ h => Subtype.ext (Set.ext h)
  refine ⟨_, inferInstance, v, fun s => s.prop.choose.val, ⟨lc, ?_⟩,
    fun d => g _ d (v d).prop.choose_spec⟩
  exact fun _ hj _ => Subtype.ext (Set.ext fun i => (w i).fixed _ hj _)

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
