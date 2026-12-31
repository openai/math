module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
public import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Tightening

/-! Splitting under profile approximation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Profile

open _root_.Topology _root_.Filter Function Set TimeGroup
open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

theorem FillsRoofs.induct_split {w : ℝ} (hw : 0 < w) {P : Profile G → Prop} (h : FillsRoofs P)
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : TimeGroup G → X} (hf : Continuous f)
    {s : Set (Profile G × Profile G)} (hs : IsClosed s)
    (core : ∀ {A B : Profile G}, P A → P B → A.mass + B.mass < w →
      Disjoint (f '' tsupport A) (f '' tsupport B) → (A,B) ∈ s)
    {A B : Profile G} (hcost : A.mass + B.mass ≤ w)
    (hd : Disjoint (f '' support A) (f '' support B)) :
    (A,B) ∈ s := by
  have sur (F : Profile G) : tsupport F ⊆ Prod.fst '' F.shadow :=
    closure_minimal (fun x hx => ⟨_, F.shadow_mem ((F.nonneg x).lt_of_ne hx.symm),rfl⟩)
      (F.isRoof_shadow.compact.image continuous_fst).isClosed
  have thin (A B : Profile G) (ha : Tight A) (hb : Tight B)
      (hc : A.mass + B.mass < w) (hd : Disjoint (f '' support A) (f '' support B)) :
      (A,B) ∈ s := by
    rw [← ha.tsupport, ← hb.tsupport] at hd
    obtain ⟨F,a⟩ := h A.isRoof_shadow
    obtain ⟨V,b⟩ := h B.isRoof_shadow
    rw [← ha.profile, ← hb.profile] at hc ⊢
    refine hs.mem_of_tendsto (a.tendsto.prodMk_nhds b.tendsto) ?_
    have hp := a.shrinks.prod b.shrinks a.roof.compact b.roof.compact
    have hh : ∀ᶠ n in atTop, (F n).shadow ×ˢ (V n).shadow ⊆ {p | f p.1.1 ≠ f p.2.1} := by
      apply hp _ (isOpen_ne_fun (by fun_prop) (by fun_prop))
      intro p hp he
      exact disjoint_left.mp hd ⟨_,A.fst_shadow hp.1,he⟩ ⟨_,B.fst_shadow hp.2,rfl⟩
    filter_upwards [hh,(a.tendsto_mass.add b.tendsto_mass).eventually (gt_mem_nhds hc)] with n hn hu
    refine core (a.good n) (b.good n) hu (disjoint_left.mpr ?_)
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨x,hx',rfl⟩ := sur _ hx
    obtain ⟨y,hy',rfl⟩ := sur _ hy
    exact hn (mk_mem_prod hx' hy') he.symm
  obtain ⟨u,hu,hv,hl⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := ℝ≥0))
  obtain ⟨F,a⟩ := A.exists_tightening' (kappa G) hu.monotone hv hl
  obtain ⟨V,b⟩ := B.exists_tightening' (kappa G) hu.monotone hv hl
  apply hs.mem_of_tendsto (a.tendsto.prodMk_nhds b.tendsto)
  apply Eventually.of_forall; intro n
  apply thin _ _ (a.tight n) (b.tight n)
  · refine (add_le_add (mass_le_mass (a.bound n)) (mass_le_mass (b.bound n))).trans_lt ?_
    rw [mass_smul,mass_smul,← mul_add]
    have h0 : 0 < (u n : ℝ) := (hv n).1
    have h1 : (u n : ℝ) < 1 := by exact_mod_cast (hv n).2
    nlinarith
  · have hsup {X Y : Profile G} (hle : X ≤ Y) : support X ⊆ support Y :=
      fun x hx => (((X.nonneg x).lt_of_ne hx.symm).trans_le (hle x)).ne'
    exact hd.mono (image_mono (hsup (a.le n))) (image_mono (hsup (b.le n)))

end OAI.NumberTheory.Langlands.Profile

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Profile ArithmeticIntersections Function

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}

/-- Horizontal tangent tape properties. -/
structure PartialPacket (L : T.Level) {r : ℝ} {t : Tape B.P r} (l : t.Label L.K) :
    Prop extends l.RankedPackets where
  clear_tanKernel (x) {w} (hw : 0 ≤ w) (A) :
    (t.T w).Clear (L.tanKernel x l w A)
  rk_tanKernel (x) {w} (hw : 0 ≤ w) (A) :
    rk (L.tanKernel x l w A) = rk (l.kernel w A)
  antitone_tanKernel (x) {w} (hw : 0 ≤ w) : Antitone (L.tanKernel x l w)
  continuous_tanKernel (x) {w} (hw : 0 ≤ w) : Continuous (L.tanKernel x l w)
  tanKernel_smul (x) (z : L.Z) {w} (hw : 0 ≤ w) (A) :
    L.tanKernel (z • x) l w A = L.tanKernel x l w (A.right z)


def ThinSplit (L : T.Level) (l : t.Label L.K) (P : Profile L.K → Prop) : Prop :=
  ∀ (x : L.Pt) {w} {A E : Profile L.K}, P A → P E → A.mass + E.mass < w →
    Disjoint ((fun z => z • x) '' tsupport A) ((fun z => z • x) '' tsupport E) →
    L.tanKernel x l w A ⊔ L.tanKernel x l w E = ⊤

variable [SecondCountableTopology L.K]

theorem PartialPacket.complete (h : L.PartialPacket l)
    {P} (hd : FillsRoofs P) (core : L.ThinSplit l P) : L.PacketLaws l := by
  refine { h with split := ?_ }
  intro x w A E hw hs
  have hw0 := (add_nonneg A.mass_nonneg E.mass_nonneg).trans hw
  rcases hw0.eq_or_lt with he|hw'
  · have hc := h.codim w hw0 A
    rw [min_eq_left (he.symm.le.trans A.mass_nonneg)] at hc
    have ht : L.tanKernel x l w A = ⊤ := by
      apply eq_of_le_of_rk_ge le_top
      rw [h.rk_tanKernel _ hw0]
      rw [Sb.rk_top]
      change (t.T w).rank ≤ _
      subst w
      simpa [sub_nonpos] using hc.le
    rw [ht, top_sup_eq]
  have c := h.continuous_tanKernel x hw0
  let s := {p : Profile L.K × Profile L.K |
    L.tanKernel x l w p.1 ⊔ L.tanKernel x l w p.2 = ⊤}
  refine hd.induct_split (s := s) hw' (by fun_prop) ?_ ?_ hw hs
  · have := RankMetric.topologicalLattice (t.T w).Cut
    exact isClosed_eq ((c.comp continuous_fst).sup (c.comp continuous_snd)) continuous_const
  · exact fun a b => core x a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
