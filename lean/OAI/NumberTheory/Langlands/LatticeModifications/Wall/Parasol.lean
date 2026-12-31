module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.LiningGeometry

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {r : Reed S} {D : Setting R}


open Space

namespace RainCharts

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

lemma open_range (hx : Charted X) (hf : MiniEtale f) :
    IsOpen (Set.range (ptMap f)) := by
  obtain ⟨U, u, hu, hs⟩ := hx.atlas
  have E : Set.range (ptMap (u ≫ f)) = Set.range (ptMap f) := by
    rw [show ptMap (u ≫ f) = ptMap f ∘ ptMap u from funext (ptMap_comp _ _),
        Set.range_comp, hs.range_eq, Set.image_univ]
  rw [← E]
  have h := (hf hu).etale.smooth
  exact (Locally.isOpenMap h.flat h.locallyFinitePresentation).isOpen_range

lemma diag (hx : Charted X) (hf : MiniEtale f) :
    OpenImm (diagonal f) := by
  have := hx.fpqcSheaf
  obtain ⟨U, u, hu, hs⟩ := hx.atlas
  exact chart_diag_open hu.etale (hf hu).etale hs

variable [ChartedAPI k] [MiniEtaleAPI k]


private lemma fold (hx : Charted X) (hy : Charted Y) (hf : MiniEtale f) (n : ℕ) :
    ∃ (U : Space k) (q : U ⟶ Y) (σ : Fin n → (U ⟶ X)),
      Charted U ∧ MiniEtale q ∧ (∀ i, σ i ≫ f = q) ∧
      ∀ (A) (y : Y A) (x : Fin n → X A), (∀ i, f.app (x i) = y) →
        ∃ u : U A, q.app u = y ∧ ∀ i, (σ i).app u = x i := by
  induction n with
  | zero =>
    exact ⟨Y, 𝟙 Y, Fin.elim0, hy, MiniEtale.of_etale (ChartedAPI.etale_isIso _),
      (fun i => Fin.elim0 i), fun _ y _ _ => ⟨y, rfl, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨U, q, σ, hu, hq, eq, s⟩ := ih
    have sq := pb.isPullback f q
    refine ⟨pb f q, pb.snd f q ≫ q,
      Fin.cons (pb.fst f q) (fun i => pb.snd f q ≫ σ i),
      hx.pb hu hy _ _, (hf.base hx hy hu sq).comp hq, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · exact sq.w
      · rw [Fin.cons_succ, Category.assoc, eq]
    · intro A y x e
      obtain ⟨u, eu, ex⟩ := s A y (fun i => x i.succ) (fun _ => e _)
      refine ⟨⟨(x 0, u), (e 0).trans eu.symm⟩, eu, fun i => ?_⟩
      cases i using Fin.cases
      · rfl
      · rw [Fin.cons_succ]
        exact ex _

end RainCharts



lemma rainLCCode {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    {f : α → β} (h : IsLocallyConstant f) :
    ∃ (n : ℕ) (π : α → Fin n) (s : Fin n → α), IsLocallyConstant π ∧
      ∀ a, f (s (π a)) = f a := by
  have := h.range_finite.fintype
  let e := Fintype.equivFin (Set.range f)
  choose s hs using fun i => (e.symm i).2
  refine ⟨_, fun a => e (Set.rangeFactorization f a), s, ?_, fun _ => ?_⟩
  · apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    change IsOpen {a | e _ = i}
    simp only [← Equiv.eq_symm_apply, Subtype.ext_iff, Set.rangeFactorization_coe]
    exact IsLocallyConstant.iff_isOpen_fiber.mp h _
  · rw [hs, e.symm_apply_apply]; rfl

namespace Scan

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.Valid.rainMini (h : r.Valid) : MiniEtale r.base :=
  fun _ _ hu => ⟨hu.domain, h.etale hu⟩

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.Valid.rainDiag (h : r.Valid) :
    OpenImm (diagonal r.base) :=
  RainCharts.diag h.chart h.rainMini

/-- Local chart above the base giving a single tuple of observations. -/
structure Parasol (p : Scan D r) where
  U : Space R.k
  q : U ⟶ S.atlas r.level
  chart : PQPChart q
  σ : D.Stone → (U ⟶ r.Y)
  lc : IsLocallyConstant σ
  over (d) : σ d ≫ r.base = q
  spec (P : Prism R.k) (x : U P.R) (i : Inspector S P.R)
    (e : rainfloor i.x = q.app x) : Orbit ⊤ (fun d => (σ d).app x) (p.pick i)

variable [ChartedAPI R.k] [MiniEtaleAPI R.k] [Gutters R]

variable (p : Scan D r) (hx : PerfectQP (S.atlas r.level)) (hr : r.Valid)
include hx hr

private lemma brolly {β : Type*} {c : D.Stone → β} (hc : IsLocallyConstant c) :
    ∃ t : Parasol p, ∀ (P : Prism R.k) (x : S.atlas r.level P.R) (i : Inspector S P.R),
      rainfloor i.x = x → ∀ u, Orbit ⊤ u (p.pick i) →
      (∀ d d', c d = c d' → u d = u d') → point x P.star ∈ Set.range (ptMap t.q) := by
  obtain ⟨n, π, s, hπ, es⟩ := rainLCCode hc
  obtain ⟨U, q, σ, hu, hq, eq, hit⟩ := RainCharts.fold hr.chart hx.charted hr.rainMini n
  obtain ⟨V, hV, E⟩ := p.gutter hr.rainDiag q _ (hπ.comp σ) (fun _ => eq _)
  have hv := openImm_onSet hV
  obtain ⟨W, w, hw, hws⟩ := (hu.openImm hv).atlas
  let a := w ≫ (U.onSet V).ι
  refine ⟨⟨W, a ≫ q, hq (hw.comp hv.etale),
    fun d => a ≫ σ (π d), hπ.comp (fun j => a ≫ σ j), fun _ => by rw [Category.assoc, eq], ?_⟩, ?_⟩
  · intro P x i e
    exact (E P (a.app x) i e).mp ((w.app x).2 _)
  · intro P x i e u b hu
    have over d : r.base.app (u d) = x := by
      obtain ⟨_, -, g⟩ := b
      rw [g]
      exact (p.base _ _).trans e
    obtain ⟨z, ez, eσ⟩ := hit _ x (u ∘ s) (fun _ => over _)
    have eσ' (d) : (σ (π d)).app z = u d :=
      (eσ _).trans (hu _ d (es d))
    have mem : point z P.star ∈ V := by
      apply (E P z i (e.trans ez.symm)).mpr
      simpa only [Function.comp_apply, eσ'] using b
    rw [← range_ptMap_onSet V] at mem
    obtain ⟨y, ey⟩ := mem
    obtain ⟨v, rfl⟩ := hws y
    refine ⟨v, ?_⟩
    change ptMap ((w ≫ _) ≫ q) v = _
    rw [ptMap_comp, ptMap_comp, ey, ptMap_point, ez]

/-- A single, surjective chart describing observations everywhere. -/
lemma umbrella : ∃ t : Parasol p, Function.Surjective (ptMap t.q) := by
  have := hx.qcSepScheme
  have : Nonempty (Parasol p) := (p.brolly hx hr
    (IsLocallyConstant.const ())).nonempty
  suffices ∃ t : Parasol p, Set.univ ⊆ Set.range (ptMap t.q) from
    this.imp fun _ e x => e (Set.mem_univ x)
  apply isCompact_univ.elim_directed_cover
  · intro t
    exact RainCharts.open_range t.chart.domain.charted (MiniEtale.of_etale t.chart.etale)
  · intro x _
    obtain ⟨P, x, rfl⟩ := Prism.of_point x
    obtain ⟨i, e⟩ := gutter_watch P x
    obtain ⟨t, ht⟩ := p.brolly hx hr (p.rainLC i)
    exact Set.mem_iUnion.mpr ⟨t, ht P x i e _ (.refl _) fun _ _ => id⟩
  · intro m n
    obtain ⟨t, ht⟩ := p.brolly hx hr (m.lc.prodMk n.lc)
    have sub (k : Parasol p)
        (H : ∀ d d', (m.σ d, n.σ d) = (m.σ d', n.σ d') → k.σ d = k.σ d') :
        Set.range (ptMap k.q) ⊆ Set.range (ptMap t.q) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨P, x, rfl⟩ := Prism.of_point z
      rw [ptMap_point]
      obtain ⟨i, e⟩ := gutter_watch P (k.q.app x)
      exact ht P _ i e _ (k.spec P x i e) fun d d' h =>
        congrArg (fun f => f.app x) (H d d' h)
    exact ⟨t, sub m (fun _ _ => congrArg Prod.fst), sub n (fun _ _ => congrArg Prod.snd)⟩

end Scan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
