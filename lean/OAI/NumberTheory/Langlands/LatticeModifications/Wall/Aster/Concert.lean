module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Chorale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.ProjectAPI

/-!
# WK relations on ticket readings

Given a presentation of a MarkCH relation,
the WK relation holds itself by support enlargement, after refinement.

Sheet: labeled menu terms versus a markedcycle-step class.
Reading terms at high rigs recovers the WK germ of that class.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Filter Set Setting Plaques

section
variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

class Project : Prop where
  low_project (j : ℕ) {X Y : Node k} {u : Y.Map X} {h : u.Strict}
    (a : EO.Calibrates u.map h) (x : X.K) :
    ∃ x' : X.K, EO.part j (EO.charge x') = EO.part j (EO.charge x) ∧
      u.pull (EO.charge x') = EO.part j (u.pull (EO.charge x)) ∧ Node.Conveys j x x'
end

section Steps
variable {R : Roster} {S : Shape R} {N : Ordnance S}
    [ReelBase R] {a : ℕ} (i : R.I) (α : Type) [Finite α] [Subsingleton R.I]

namespace Year

theorem factor [R.Valid] [Lit N] [Lamp.GlowAPI R] [ScanAPI R]
    {q t : Year N a} (l : q ≤ t) {d : N.D.Dye α} (ok : q.Accept d) :
    ∀ᶠ Y : N.Rig in atTop, ∀ {u : q.Sel i Y α}, u.Reads Y.r.scan (q.yes.light i d) →
      ∀ (s : Seat (rig Y)) (le : cap (small Y u) ⊆ s.cap),
      ∃ b : s.node.Map (t.node i α), bill s (small Y u) le = b.trans (step l i α) := by
  obtain ⟨y,my,h⟩ := child l ok
  let f := q.yes.down t.yes l i α
  have rf := Lamp.down_reads q.yes t.yes l i ok.clear my.clear h
  filter_upwards [sel Lit.body t i y]
  rintro Y ⟨v,mv⟩ u mu s le
  obtain rfl : u = v.trans f := sel_unique mu (mv.trans rf)
  have sub : cap (small Y v) ⊆ s.cap := by
    rw [cap, ← q.yes.down_band t.yes l i α, ← preimage_comp, ← ptMap_comp']
    exact le
  have z : bill s (small Y (v.trans f)) le =
      (bill s (small Y v) sub).trans (step l i α) :=
    Seat.trans s (band t.yes i α) (band q.yes i α) (small Y v) f sub (step l i α).sub le
  exact ⟨_,z⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [EAPI R.k] [Piezo R.k] [CrownAPI S] [ReelWarm R]

theorem calibration (q : Year N a) :
    ∀ᶠ t in atTop, ∃ l : q ≤ t,
      EO.Calibrates (step l i α).map (strict l i α) := by
  filter_upwards [q.tunes i α]
  rintro t ⟨l,s⟩
  exact ⟨l, fun z => by rw [← (strict l i α).pull_eq]; exact s.parts z,
    fun z => by rw [← (strict l i α).pull_eq]; exact s.lift z,
    s.ker⟩

/-- Calibration twice, capturing all sufficiently late activations. -/
theorem activation [R.Valid] [Lit N] [Lamp.GlowAPI R] [ScanAPI R]
    (q : Year N a) {d : N.D.Dye α} (ok : q.Accept d) :
    ∃ r t, ∃ (l : q ≤ r) (m : r ≤ t),
    EO.Calibrates (step l i α).map (strict l i α) ∧
    EO.Calibrates (step m i α).map (strict m i α) ∧
    ∀ᶠ Y : N.Rig in atTop, ∀ {u : q.Sel i Y α}, u.Reads Y.r.scan (q.yes.light i d) →
      ∀ (s : Seat (rig Y)) (le : cap (small Y u) ⊆ s.cap),
      ∃ b : s.node.Map (t.node i α),
        bill s (small Y u) le = b.trans ((step m i α).trans (step l i α)) := by
  obtain ⟨r,l,g⟩ := (q.calibration i α).exists
  obtain ⟨t,m,h⟩ := (r.calibration i α).exists
  exact ⟨r,t,l,m,g,h,by
    rw [step_trans]
    exact factor i α (l.trans m) ok⟩

end Year
end Steps

variable {R : Roster} {S : Shape R} {N : Ordnance S}
    [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelLegend R]
    {i : R.I} {e : (S.profile i).Aux → ℕ}

namespace Year
variable {a : ℕ} {x : S.Scroll i a} {q : Year N a} {w : (q.node i Unit).K}
    [ReelLegible R] [EAPI R.k] [Subsingleton R.I] [Piezo R.k]

/-- Any witness, on the same palette. -/
lemma project [Project R.k] [CrownAPI S] [ReelWarm R] {j : ℕ}
    (h : EO.part j (EO.charge w) = EO.part j (q.yes.legend i e x)) :
    ∃ v, q.Ticket i j e x v ∧
      EO.part j (EO.charge v) = EO.part j (q.yes.legend i e x) ∧ Node.Conveys j w v := by
  obtain ⟨t,l,c⟩ := (q.calibration i Unit).exists
  obtain ⟨v,p,d,m⟩ := Project.low_project j c w
  rw [← Node.Map.pull_part,h] at d
  exact ⟨v,⟨t,l,d.trans (part_step l)⟩,p.trans h,m⟩

variable [R.Valid] [Lit N] [Lamp.GlowAPI R] [ScanAPI R]

/-- On activation, retaining precise support (or any specified enlargement). -/
lemma Ticket.present {j : ℤ} (p : q.Ticket i j e x w) {d : N.D.Dye Unit} (ok : q.Accept d) :
    ∀ᶠ Y : N.Rig in atTop, ∀ {u : q.Sel i Y Unit}, u.Reads Y.r.scan (q.yes.light i d) →
      ∀ (s : Seat (rig Y)) (le : cap (small Y u) ⊆ s.cap),
        EO.charge ((bill s (small Y u) le).kPull w) =
          (bill s (small Y u) le).pull (EO.part j (q.yes.legend i e x)) := by
  obtain ⟨t,l,g⟩ := p
  filter_upwards [factor i Unit l ok]
  intro Y H u mu s le
  obtain ⟨b,z⟩ := H mu s le
  refine (Piezo.pull_charge (bill s _ le) w).symm.trans ?_
  rw [z,Node.Map.pull_trans,Node.Map.pull_trans,g,part_step]

end Year

variable {j : ℤ}

structure Sheet (N : Ordnance S) (i : R.I) (j : ℤ) (e) where
  a : ℕ
  q : Year N a
  x : S.Scroll i a
  w : (q.node i Unit).K
  ticket : q.Ticket i j e x w
  P : N.D.Batch
  s : Finset ℤ
  k : ℤ
  test (u) : q.Key (P.V u) (P.plaque u)
  large : R.band a ⊆ s.image (· + k)

namespace Sheet
variable (m : Sheet N i j e)

abbrev Index := m.P.I × m.s

abbrev dye (r : m.Index) :=
  Dye.one (r.2.val + m.k) (flood m.q.lock (m.P.plaque r.1))

abbrev ask [R.Valid] (r : m.Index) : Ask N :=
  ⟨_,_, m.dye r, Dye.ok_one _ (Year.key_flood (m.test r.1))⟩

abbrev cost (c : m.P.I → ℂ) : m.Index → ℂ := m.P.factors _ c

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

abbrev tune (c : m.P.I → ℂ) := MarkCH.inject N.D.stepRep m.x (m.P.step c)

variable [ReelLegible R] [EAPI R.k] [Piezo R.k] [Subsingleton R.I] [CrownAPI S]
    [ReelWarm R] [R.Valid] [Lit N] [ScanAPI R] [Lamp.GlowAPI R]

lemma sheet (c : m.P.I → ℂ) :
    chorale N i j e (m.tune c) = ∑ r, m.cost c r • m.q.hear i (m.dye r) m.w := by
  rw [tune,Batch.step,map_sum,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul,map_smul,chorale_bit m.ticket (m.P.co u) (m.test u) m.large,
    Finset.sum_image (add_left_injective m.k).injOn, ← Finset.sum_attach, ← mul_smul, Finset.smul_sum]
  rfl

def sound (c : m.P.I → ℂ) (z : Labeled N) : ℂ :=
  ∑ r, m.cost c r • m.q.spot i (m.dye r) z m.w

lemma sheet_sound (c : m.P.I → ℂ) :
    chorale N i j e (m.tune c) = m.sound c := by
  let f r z := m.cost c r • m.q.spot i (m.dye r) z m.w
  rw [m.sheet, show m.sound c = ∑ r, f r by funext; rw [Finset.sum_apply]; rfl]
  exact (map_sum (Germ.coeAddHom (season N i)) f _).symm

end Sheet

namespace Sheet
variable (m : Sheet N i j e) {Y : N.Rig}

/-- Installed at a common support. -/
structure Play {Y : N.Rig} (s : Seat (rig Y)) where
  u : m.Index → m.q.Sel i Y Unit
  reads (r) : (u r).Reads Y.r.scan (m.q.yes.light i (m.dye r))
  le (r) : cap (small Y (u r)) ⊆ s.cap

variable {m} {s : Seat (rig Y)}

abbrev Play.touch (p : m.Play s) (r) := bill s _ (p.le r)

abbrev Play.term (p : m.Play s) (r) := (p.touch r).kPull m.w

lemma Play.sound_eq [ScanAPI R] (p : m.Play s) (c) (t : s.node.K →ₗ[ℚ] ℂ) :
    m.sound c ⟨Y,s,t⟩ = ∑ r, m.cost c r • t (p.term r) := by
  refine Finset.sum_congr rfl fun r _ => congrArg (m.cost c r • · : ℂ → ℂ) ?_
  exact DFunLike.congr_fun (Year.spot_eq ⟨Y,s,t⟩ (p.reads r) (p.le r)) _

variable (m) [R.Valid]

lemma playable {l} (h : ∀ r, m.ask r ∈ l) (g : Serves Y s i l) :
    Nonempty (m.Play s) := by
  choose u v le using fun r => g _ (h r)
  exact ⟨u,v,le⟩

end Sheet

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k]
    [ReelLegible R] [EAPI R.k] [Piezo R.k] [Subsingleton R.I] [CrownAPI S]
    [ReelWarm R] [R.Valid] [Lit N] [ScanAPI R] [Lamp.GlowAPI R]

theorem chorale_high [ProperCancel (Space R.k)] {u} (h : (S.profile i).dim u < e u) :
    chorale N i j e = 0 := by
  apply MarkCH.inject_ext
  intro a x z
  obtain ⟨q⟩ : Nonempty (Year N a) := inferInstance
  exact silence q (by rw [q.yes.legend_zero i h, map_zero]) z

theorem chorale_grade
    [BMLaws (Space R.k)] [CycleAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
    {n : ℤ} (h : n ≠ (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j) :
    MarkCH.grade N.D.stepRep (S.profile i).word n ≤ LinearMap.ker (chorale N i j e) := by
  apply MarkCH.grade_le_inject
  intro a x z hm
  obtain ⟨q⟩ : Nonempty (Year N a) := inferInstance
  exact silence q ((q.yes.legend_degree i e hm).part_zero (q.node i Unit).closed (by omega)) z

variable [ProperCancel (Space R.k)]

universe u

/-- WK relation, by tests with arbitrary functionals. -/
theorem concert {ι : Type u} [Fintype ι] {j : ι → ℤ} {e : ι → (S.profile i).Aux → ℕ}
    (m : ∀ b : ι, Sheet N i (j b) (e b)) (c : ∀ b, (m b).P.I → ℂ)
    (h : ∑ b, chorale N i (j b) (e b) ((m b).tune (c b)) = 0) :
    ∃ l, (∀ b r, (m b).ask r ∈ l) ∧
      ∀ᶠ Y : N.Rig in atTop, ∀ s, Serves Y s i l → ∀ (p : ∀ b, (m b).Play s)
        (t : s.node.K →ₗ[ℚ] ℂ),
        ∑ b, ∑ r, (m b).cost (c b) r • t ((p b).term r) = 0 := by
  classical
  let f b := (m b).sound (c b)
  simp_rw [Sheet.sheet_sound] at h
  obtain ⟨l,g⟩ := Germ.coe_eq.mp
    (show (((∑ b, f b : Labeled N → ℂ) : Ledger N i)) = (0 : Labeled N → ℂ) from
      (map_sum (Germ.coeAddHom (season N i)) f _).trans h)
  let qs (a : (b : ι) × (m b).Index) := (m a.1).ask a.2
  refine ⟨l ∪ Finset.univ.image qs, fun b r => Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨b,r⟩,Finset.mem_univ _,rfl⟩),?_⟩
  filter_upwards [g] with Y g
  intro s ok p t
  have z : (∑ b, f b) ⟨Y,s,t⟩ = 0 := g _ fun a ha => ok a (Finset.mem_union_left _ ha)
  rw [Finset.sum_apply] at z
  exact (Finset.sum_congr rfl fun b _ => ((p b).sound_eq (c b) t).symm).trans z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
