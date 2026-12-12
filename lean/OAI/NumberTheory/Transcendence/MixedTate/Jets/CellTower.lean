module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellPure
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellRational
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsOrbit

/-!
# From a parametrized cell to the tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

open Groups Flags Set Matrix

variable {g : ℕ}

section

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Movement in one chart. -/
def Moves (a : GLFlag g) (x y : Flag g R) : Prop := Admissible a x ∧ act a x = y

variable {a b : GLFlag g} {x y z : Flag g R}

theorem Moves.inv (h : Moves a x y) : Moves a⁻¹ y x := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.inv, act_inv h⟩

theorem Moves.mul (h : Moves a y z) (j : Moves b x y) : Moves (a*b) x z := by
  obtain ⟨j, rfl⟩ := j
  obtain ⟨h, rfl⟩ := h
  exact act_comp j h

theorem Moves.one (x : Flag g R) : Moves 1 x x :=
  ⟨admissible_one x, act_one x⟩

theorem Moves.eq (h : Moves a x y) (j : Moves a x z) : y = z :=
  h.2.symm.trans j.2

theorem Moves.eq_iff (h : Moves a x y) (j : Moves b x z) :
    y = z ↔ Moves (a⁻¹*b) x x :=
  ⟨fun e => h.inv.mul (e ▸ j), fun k => (show Moves b x y by simpa using h.mul k).eq j⟩

theorem Moves.map {S : Type} [CommRing S] [Algebra ℂ S]
    (h : Moves a x y) (φ : R →ₐ[ℂ] S) :
    Moves a (x.map φ) (y.map φ) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.map φ, act_map φ h⟩

end

variable {A B : Type} [Preaffine A] [Preaffine B]
variable {ι : Type} {r s : ℕ}
variable {M : Subgroup (GLFlag g)} {E : IntermediateField qbar ℂ}

/-- Cell map and generic compatible jets. -/
structure CellMap (M : Subgroup (GLFlag g)) (μ : A → GLFlag g) : Prop where
  irr : ZIrreducible (univ : Set A)
  closed : ZClosed (M : Set (GLFlag g))
  reg : Regular μ
  mem : ∀ p, μ p ∈ M
  dense : (M : Set (GLFlag g)) ⊆ zClosure (range μ)

structure JetData (E : IntermediateField qbar ℂ) (M : Subgroup (GLFlag g))
    (J : ∀ r, FlagJet g ι r) : Prop where
  orbitResult : ∀ r, OrbitResult E M (J r)
  trunc {s r : ℕ} (h : s ≤ r) : (J r).map (Jet.trunc h) = J s

/-- Coordinates for an orbit via the cell. -/
structure Chart (μ : A → GLFlag g) (j : FlagJet g ι r) (f : A → B) : Prop where
  reg : Regular f
  surj : Function.Surjective f
  eq : ∀ p q, Moves ((μ p)⁻¹ * μ q) j j ↔ f p = f q

variable {μ : A → GLFlag g} {j : FlagJet g ι r} {f : A → B} {J : ∀ r, FlagJet g ι r}

theorem CellMap.irrM (h : CellMap M μ) :
    ZIrreducible (M : Set (GLFlag g)) := by
  have hi := h.irr.image h.reg
  rw [image_univ] at hi
  exact hi.of_subset_zClosure (range_subset_iff.mpr h.mem) h.dense

variable [Fintype ι]

theorem CellMap.piece (h : CellMap M μ) (j : FlagJet g ι r) :
    Piece (orbit 1 M j) :=
  ⟨zConstructible_orbit h.closed _ _,
    zIrreducible_orbit h.irrM ⟨_, mem_orbit_self ..⟩⟩

omit [Fintype ι] in
theorem JetData.generic (h : JetData E M J) (r) :
    Generic E (orbit 1 M (J r)) (J r) (jetField (J r)) := by
  have ho := h.orbitResult r
  have hm := mem_orbit_self M (J r)
  have h1 : IsRationalPoint qbar (1 : GLFlag g) := fun _ _ => twist_one _
  exact ⟨ho.defined _ h1, hm, by simpa using (ho.generic _ h1 ⟨_, hm⟩).2,
    fun _ => jetField_le_iff⟩

def chartGraph (μ : A → GLFlag g) (j : FlagJet g ι r) (f : A → B) :
    Set (FlagJet g ι r × B) :=
  {p | ∃ a, Moves (μ a) j p.1 ∧ f a = p.2}

variable [Affine A] [Affine B]

theorem Chart.corr (c : Chart μ j f) (h : CellMap M μ) :
    Corr (orbit 1 M j) univ (chartGraph μ j f) := by
  refine ⟨h.piece _, ⟨zConstructible_univ, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← c.surj.range_eq, ← image_univ]
    exact h.irr.image c.reg
  · let v : Set (A × FlagJet g ι r × B) :=
      {x | Moves (μ x.1) j x.2.1} ∩ {x | f x.1 = x.2.2}
    have hv : ZClosed v :=
      (zClosed_act (h.reg.comp' regular_fst) regular_const regular_snd.fst).inter
        ((c.reg.comp' regular_fst).zClosed_eq regular_snd.snd)
    convert hv.zConstructible.image regular_snd using 1
    ext p
    simp [chartGraph, v]
  · rintro p ⟨a, ha, -⟩
    exact ⟨mem_orbit_one.mpr ⟨_, h.mem _, ha⟩, trivial⟩
  · rintro p ⟨a, ha, hp⟩ q ⟨b, hb, hq⟩
    rw [ha.eq_iff hb, c.eq, hp, hq]
  · intro y hy
    obtain ⟨m, hm, ha, rfl⟩ := mem_orbit_one.mp hy
    exact act_mem_zClosure regular_id regular_const (by
      rintro _ ⟨p, rfl⟩ g
      exact ⟨(_, f p), ⟨p, ⟨g, rfl⟩, rfl⟩, rfl⟩) (h.dense hm) ha
  · let d := {p | Admissible (μ p) j}
    have hd : ZOpen d := zOpen_admissible h.reg regular_const
    have hne : d.Nonempty := by
      obtain ⟨_, hj, a, rfl⟩ := zClosure_nonempty.mp ⟨_,
        (zOpen_admissible regular_id regular_const).inter_zClosure
          ⟨admissible_one j, h.dense M.one_mem⟩⟩
      exact ⟨a, hj⟩
    have hx := h.irr.zClosure_inter hd (by simpa)
    rw [univ_inter, zClosure_univ] at hx
    intro y _
    obtain ⟨p, rfl⟩ := c.surj y
    exact c.reg.mapsTo_zClosure (u := Prod.snd '' chartGraph μ j f)
      (fun q hq => ⟨(act (μ q) j, _), ⟨q, ⟨hq, rfl⟩, rfl⟩, rfl⟩)
      (show p ∈ zClosure d by rw [hx]; trivial)

theorem Chart.first (c : Chart μ (J r) f) (jet : JetData E M J) (h : CellMap M μ)
    (b : RatAll B) :
    PureStep E (E ⊔ jetField (J r)) (jetField (J r)) (dimAll B) := by
  let graph := (fun y : B => (y, (0 : ℂ), y)) '' univ
  have hc : Corr univ ({0} ×ˢ univ) graph := Corr.of_inj b.piece
    ((Piece.singleton 0).prod b.piece) (regular_const.prodMk regular_id) (fun _ _ => ⟨rfl, trivial⟩)
    (fun _ _ _ _ hp => congrArg Prod.snd hp)
    (by rintro ⟨_, y⟩ ⟨rfl, _⟩; exact subset_zClosure ⟨y, trivial, rfl⟩)
  have e := (c.corr h).trans hc
  simpa only [sup_bot_eq] using (jet.generic _).step_of_rational
    (f := fun _ => (0 : ℂ)) (Piece.singleton _) (generic_zero _) regular_const
    (fun _ _ _ => map_zero _) b rfl e (fun _ hp => Eq.symm (e.sub hp).2.1)

theorem Chart.step {Z : Type} [Preaffine Z] [Affine Z]
    (hs : s ≤ r) (cs : Chart μ (J s) f) {v : A → Z}
    (cr : Chart μ (J r) (fun a => (f a, v a)))
    (jet : JetData E M J) (h : CellMap M μ) (hz : RatAll Z) :
    PureStep (E ⊔ jetField (J s)) (E ⊔ jetField (J r)) (jetField (J r)) (dimAll Z) := by
  let t : FlagJet g ι r → FlagJet g ι s := fun x => x.map (Jet.trunc hs)
  have ht : Regular t := regular_matrix fun i j =>
    (Jet.regular_trunc hs).comp' (regular_id.matrix_apply i j)
  have he : EquivariantOver qbar t :=
    fun σ _ x => Matrix.ext fun _ _ => Jet.twist_trunc σ hs _
  have hg := jet.generic s
  have hg' : Generic E (orbit 1 M (J s)) (t (J r)) (jetField (J s)) := by
    rwa [show t (J r) = J s from jet.trunc hs]
  have hs' := cs.corr h
  have hr := cr.corr h
  rw [← univ_prod_univ] at hr
  apply (jet.generic r).step_of_rational hs'.left hg' ht he hz rfl
    (hr.trans (hs'.symm.prod (Corr.refl hz.piece)))
  rintro ⟨x, y⟩ ⟨p, ⟨a, hax, rfl⟩, ⟨⟨⟨b, x'⟩, ⟨z, w⟩⟩, ⟨hb, _⟩, e⟩⟩
  obtain ⟨e', rfl⟩ : (b, z) = (f a, v a) ∧ (x', w) = y := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  have ha : Moves (μ a) (J s) (t x) := by
    rw [← jet.trunc hs]
    exact hax.map _
  have hm : (t x, f a) ∈ chartGraph μ (J s) f := ⟨a, ha, rfl⟩
  exact (hs'.symm.eq (mem_image_of_mem Prod.swap hm) hb).mp rfl

theorem Chart.same (hs : s ≤ r) (cs : Chart μ (J s) f)
    (cr : Chart μ (J r) f) (jet : JetData E M J) (h : CellMap M μ) :
    E ⊔ jetField (J r) = E ⊔ jetField (J s) := by
  have cr' : Chart μ (J r) (fun a => (f a, (0 : Fin 0 → ℂ))) :=
    ⟨cr.reg.prodMk regular_const, by
      rintro ⟨x, y⟩; obtain ⟨a, rfl⟩ := cr.surj x
      exact ⟨a, Prod.ext rfl (Subsingleton.elim ..)⟩,
      fun p q => by rw [cr.eq, Prod.mk.injEq, and_iff_left rfl]⟩
  have e := Chart.step hs cs cr' jet h (.aff 0)
  change PureStep _ _ _ (zdim (Aff 0)) at e
  rw [zdim_Aff] at e
  obtain ⟨z, _, hz, _⟩ := e
  simpa using hz

variable {X D Y : Type}
    [Preaffine X] [Preaffine D] [Preaffine Y] [Affine X] [Affine D] [Affine Y]

/-- A parametrization with three independent coordinates controlling the successive jets
gives the full tower. -/
theorem tower (jet : JetData E M J) (h : CellMap M μ) {d e : ℕ}
    {x : A → X} {q : A → D} {y : A → Y}
    (hreg : Regular fun a => ((x a, q a), y a))
    (hs : Function.Surjective fun a => ((x a, q a), y a))
    (hx : RatAll X) (hq : RatAll D) (hy : RatAll Y)
    (hd : dimAll X = d) (hd' : dimAll Y = d) (he : e = 2*d + dimAll D)
    (eq : ∀ r a b, Moves ((μ a)⁻¹ * μ b) (J r) (J r) ↔
      x a = x b ∧ (1 ≤ r → q a = q b) ∧ (2 ≤ r → y a = y b)) :
    Tower E d e (fun r => jetField (J r)) := by
  obtain ⟨a₀, _⟩ := h.irr.nonempty
  have : Nonempty Y := ⟨y a₀⟩
  have : Nonempty D := ⟨q a₀⟩
  have c1 : Chart μ (J 1) (fun a => (x a, q a)) :=
    ⟨hreg.fst, Prod.fst_surjective.comp hs, fun _ _ => by rw [eq]; simp⟩
  have c0 : Chart μ (J 0) x :=
    ⟨c1.reg.fst, Prod.fst_surjective.comp c1.surj, fun _ _ => by rw [eq]; simp⟩
  have cr (r) (hr : 2 ≤ r) : Chart μ (J r) (fun a => ((x a, q a), y a)) :=
    ⟨hreg, hs, fun _ _ => by rw [eq]; simp [hr, show 1 ≤ r by omega, and_assoc]⟩
  have c2 := cr 2 le_rfl
  refine ⟨by omega, hd ▸ c0.first jet h hx, ?_, hd' ▸ Chart.step (by decide) c1 c2 jet h hy,
    fun r hr => Chart.same hr c2 (cr r hr) jet h⟩
  rw [show e - 2*d = dimAll D by omega]
  exact Chart.step (by decide) c0 c1 jet h hq

omit [Fintype ι] in
theorem CellMap.ratio (h : CellMap M μ) {m} (hm : m ∈ M) :
    ∃ a b, (μ a)⁻¹ * μ b = m := by
  let v := (· * m) '' range μ
  have hd : (M : Set (GLFlag g)) ⊆ zClosure v := by
    intro b hb
    rw [← inv_mul_cancel_right b m]
    exact (regular_id.mul regular_const).image_zClosure_subset
      ⟨_, h.dense (M.mul_mem hb (M.inv_mem hm)), rfl⟩
  have hu : range μ ⊆ M := range_subset_iff.mpr h.mem
  have hv : v ⊆ M := image_subset_iff.mpr fun _ hx => M.mul_mem (hu hx) hm
  obtain ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, e⟩ := zClosure_nonempty.mp
    (h.irrM.nonempty.mono (dense_inter h.reg.zConstructible_range hu h.dense hv hd))
  exact ⟨a, b, by rw [← e, inv_mul_cancel_left]⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
