module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Paths
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.CanonicalComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.StagePrices

/-! # FourierGateBounds prices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ComplexGL Shear Filter Topology
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.Alphabet

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {m : ℕ} {X Y : Track F} {c : Cart m X} {d : Cart m Y}
  {x : F.room c.reel} {y : F.room d.reel}

local notation "Raw" => Dome F.C F.Bin
local notation "ub" => (F.u : Filter F.J)

section
variable {a : ∀ j, Dome F.C F.Bin (X j)} {g : FourierGates X} {r : ℝ}

section
omit [OriginalSpaceLaws] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

lemma Ceiling.constant (h : ∀ j, Light (g j)) (k : ∀ j, peak (g j) / F.unit m ≤ r) :
    Ceiling g m r :=
  ⟨h, fun _ p => .of_forall fun j => (k j).trans (le_add_of_nonneg_right p.le)⟩

lemma Ceiling.mono (h : Ceiling g m r) {p : ℝ} (k : r ≤ p) : Ceiling g m p :=
  ⟨h.1,fun e he => (h.2 e he).mono (fun _ b => b.trans (add_le_add_left k _))⟩

lemma ceiling_uni (h : ∀ j i, Uni (g j i)) : Ceiling g m 0 := by
  have k j i : drift (g j) i = 0 := by
    rw [drift,sd_pitch_complex (h j i) .one (d := 0) (by rw [wave_zero,mul_one,mul_one])]
    simp [sd,center]
  apply Ceiling.constant (fun j => ⟨0,.of_forall (fun i => (k j i).le)⟩)
  simp [peak,funext (k _),tendsto_const_nhds.limUnder_eq]

end

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma Ceiling.carry (h : Ceiling g m r) (l : c.Load a x) {p : ℝ}
    (k : ∀ᶠ j in ub, fare (a j) (g j) ≤ peak (g j) + p) :
    c.Deal x g (r + p / F.unit m) := by
  have w ε (hε : 0 < ε) : c.Deal x g (r + p / F.unit m + ε) := by
    apply l.deal fun j => (h.1 j).floats
    filter_upwards [k,h.2 ε hε] with j h1 h2
    apply le_trans (div_le_div_of_nonneg_right h1 (F.unit_pos _).le)
    rw [add_div,add_right_comm r]
    exact add_le_add_left h2 _
  exact ⟨(w 1 zero_lt_one).usable, le_of_forall_pos_le_add (fun ε p => (w ε p).le)⟩

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma Ceiling.lift (h : Ceiling g m r) (l : c.Load a x)
    (k : ∀ᶠ j in ub, fare (a j) (g j) ≤ peak (g j)) :
    c.Deal x g r := by
  simpa using h.carry l (p := 0) (by simpa)

end

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma Up.mono {P Q} (h : Up c x P) (k : ∀ j a, P j a → Q j a) : Up c x Q :=
  let ⟨_,l,t⟩ := h; ⟨_,l,t.mono fun j => k j _⟩

lemma TapUp.shows {l} (t : TapUp c x l) {Z : F.J → F.ι → Type} (f : ∀ j i, X j i → Z j i) :
    Up c x (fun j a => Shows l a (f j)) :=
  Up.mono t fun _ _ h => h.shows _

lemma Ice.price {t} (i : Ice c x t) : QuantumGatePrice c x := by
  have p : ∀ g r, Ceiling g m r → c.Deal x g r := fun _ _ h =>
    h.lift i.2 (.of_forall fun j => (dome_haar F.Bin (i.1 j) (F.k*t)).bill (h.1 j))
  exact ⟨fun _ u => p _ _ (ceiling_uni u),p⟩

section
variable [PreservesMeans] {Z : F.J → F.ι → Type} {f : ∀ j i, X j i → Z j i} {t : ℝ}

lemma Up.spout (xs : Up c x (fun j a => Shows t a (f j))) (i : Ice d y t) :
    LiftedTap c x f t d y := by
  obtain ⟨_,l,p⟩ := xs
  have w : ∀ (g : ∀ j i, X j i → ComplexGL (Y j i)), (∀ j, Through (Same (f j)) (g j)) → ∀ r,
      Ceiling (X := fun j => X j ◇ Y j) (fun j => Tube.blocks (g j)) m r →
      (c.pair d).Deal (x ⊠ y) (fun j => Tube.blocks (g j)) r := fun _ k _ h =>
    h.lift (l.pair i.2) (p.mono fun j a => (a.spout (i.1 j)).matched _ (k j) (h.1 j))
  refine ⟨fun _ k u => w _ k _ (ceiling_uni (fun j => uni_blocks (u j))), w, ?_⟩
  rintro _ ⟨_,s,b⟩ _ k _ _ h
  exact h.lift (s.pair i.2) (b.mono fun j a => (a.1.spout (i.1 j)).colors _ _ _ (k j) a.2 (h.1 j))

variable (F)

lemma fourierGateBounds : FourierGateBounds F where
  zero _ := ceiling_uni
  quantum _ _ _ := Ice.price
  showId _ _ _ t := t.shows _
  diagonal := by
    rintro m X c x _ f t ⟨_,l,p⟩ g k r h
    exact h.lift l (p.mono fun j a => a.bill (k j) (h.1 j))
  matched _ _ _ _ _ h _ _ := h.spout

end

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma load_near {a : ∀ j, Raw (X j)} (h : c.Load a x)
    {r : ℝ} (b : ∀ j, Raw (X j)) (k : ∀ᶠ j in ub, dist (a j) (b j) ≤ r) :
    ∃ p, c.Load b p := by
  obtain ⟨_,_,l,_⟩ := h
  obtain ⟨s,m⟩ := l.bounded
  apply WireLimit.portray_exists c.birth
  refine ⟨F.ratio*r+s,?_⟩
  filter_upwards [k,m] with j kj mj
  apply le_trans (mul_le_mul_of_nonneg_left
    (dist_triangle _ (run (c.board j) (a j)) _) F.ratio_pos.le)
  rw [dist_run, dist_comm (b j) (a j),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left kj F.ratio_pos.le) mj

section
variable (F) (m n : ℕ) (A : Type) [Alphabet A] [PreservesMeans]

lemma melt_price : ThermalGatePrices F m n A where
  ghost := by
    rintro X c x l ⟨_,xl,t⟩ d y u i K f p dep r h
    rw [tilt,← mul_div_assoc,← mul_div_assoc]
    exact h.carry (xl.pair i.2)
      (t.mono fun j tj => streams.ghost _ _ _ tj _ _ (dep j) (h.1 j))
  label := by
    rintro Y d y l u i le c x K L s ⟨_,xl,t⟩ f p dep r h
    rw [tilt,← mul_div_assoc,← mul_div_assoc]
    exact h.carry (xl.pair i.2)
      (t.mono fun j tj => streams.label (i.1 j) _ _ _ le s tj _ _ (dep j) (h.1 j))
  pressExists d y l u i _ f := by
    have w : dist (diagonalTap _ u) (press (F := F) n f l u) = _ := dist_press ..
    obtain ⟨p,h⟩ := load_near i.2 _ (.of_forall fun _ => w.le)
    refine ⟨p,h,tendsto_nhds_unique (i.2.dist h) ?_⟩
    simp_rw [w,tilt,← mul_div_assoc]
    exact tendsto_const_nhds

end

omit [OriginalSpaceLaws] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma tilt_birth (F : ThermalInput) (m d : ℕ) (h : d ≤ m) :
    tilt F m (m-d) = 1/√(2^d) := by
  rw [tilt, ThermalInput.unit,ThermalInput.unit]
  nth_rw 2 [← Nat.sub_add_cancel h]
  rw [pow_add,show √(2^d) = √2 ^ d by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √2 ^ d),pow_right_comm,Real.sq_sqrt (by norm_num)]]
  have := F.k_pos
  field_simp

lemma Ice.tap {u} (h : Ice c x u) : TapUp c x u :=
  ⟨_,h.2,.of_forall fun j => .bulb (h.1 j) le_rfl le_rfl⟩

section
variable (F) (Q : Type) [Finite Q] [Nonempty Q]

lemma scale : QuantumScaleBounds F Q where
  tap _ _ _ := Ice.tap
  snow m u := ⟨fun _ => F.warm_page .., (snow F m Q).load u⟩
  late m d h u := ⟨fun _ => F.warm_page .., (delayedQuantumRegister F m Q d h).load u⟩
  beam m u := ⟨_,Cart.load_ofReel (F.paint_beam Q m u) _,
    (F.bottom_le u).mono fun _ h => .bulb (F.warm_page ..) h le_rfl⟩
  lateBeam m d hd u := ⟨_,Cart.load_delay _ (F.paint_beam Q (m-d) u),
    (F.bottom_le u).mono fun _ h => .bulb (F.warm_page ..) h le_rfl⟩
  path {m n} d _ _ u v y z := by
    rw [tendsto_nhds_unique (y.2.dist z.2)
      (tendsto_const_nhds (x := dist (F.flask n Q u u) (F.flask n Q v v) / F.unit m)),div_pow,
      F.dist_flask_sq n Q le_rfl le_rfl,tilt,div_pow]
    ring
  join {m n} R _ _ _ _ _ _ u y z := by
    refine ⟨fun _ => F.warm_page .., ?_⟩
    beta_reduce
    rw [show diagonalTap _ u = _ from (F.zip_flask n Q R u u).symm]
    exact (y.2.pair z.2).turn (fun _ => F.zipG n Q R)
  joinTap := by
    rintro m n R _ _ d e y z u ⟨_,h,s⟩ ⟨_,k,t⟩
    refine ⟨_,(h.pair k).turn (fun _ => F.zipG n Q R),?_⟩
    filter_upwards [s,t] with _ s t
    exact .perm _ (s.pack t)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
