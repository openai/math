module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Sundial
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
import OAI.NumberTheory.Langlands.LatticeModifications.MintMark
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Unary depth sweep at an actual framed plaque

* `dayK_le`: day stabilizer of residual position of a pose is inside unit level.
* `Packs.matches_all`: finite residual day register capturing endpoints, given finite
  cover by small balls from poses.
* `Spangles`: criterion to extrapolate earnings through positive depths
  from a finite stencil of poses.
* `sweep`/`pay`: locating a positive charge over the front; `tier` traps poses
  above the front.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-! ## Residual days -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Tags.String

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} (g : Rise l Unit)

abbrev coils : g.Tags := fun _ _ => Coil.beta p
abbrev q := g.quake (coils g) ()
abbrev Scene := g.scene g.base (coils g)
lemma beta (j) : (Scene g).tag j = Coil.beta p := rfl
abbrev σ (x : (Scene g).Strings) : (q g).String false := x ()
abbrev υ (x : (q g).String false) : (Scene g).Strings := fun _ => x
abbrev lattice (l : S.Scope p) := Coset.mk l.field.W (1 : Gauge S.n S.Emb l.field.Frame)
abbrev Day := l.RootDay (g.y ())

lemma β_synch : TagSynch (Digit.logP p) ((q g).tag) (l.dawn (g.y ())).tag := by
  intro i
  change (Coil.beta p).α - (Tag.residual _ _).α ∈ _
  rw [Coil.beta, Tag.standard_α, Tag.residual_α, sub_right_comm, sub_self, zero_sub]
  apply neg_mem
  rw [Tags.integralDepth, div_self (Digit.logP_pos p).ne', Witt.teichmuller_mem_bracket]
  change ‖Tilt.pFlat p‖ ≤ ((p:ℕ) : ℝ) ^ (-1 : ℝ)
  rw [Tilt.norm_pFlat, Real.rpow_neg_one]

lemma β_standard (p : Nat.Primes) : ∃ q hq, Coil.beta p = Tag.standard p q hq ∧ q ≠ 0 := by
  unfold Coil.beta
  refine ⟨_,_,rfl,norm_pos_iff.mp ?_⟩
  rw [Tilt.norm_pFlat]
  have h := p.property.pos
  positivity

def Retags : Prop :=
  ∀ x : (q g).String false, ∃ y : Day g, Synch (Digit.logP p) y x

variable (c : (g.shape g.base).Center)
abbrev exemplar := c.Paradigm (Scene g) _ (beta g)

variable {g c}

lemma close {x} (hx : exemplar g c x) :
    ∃ d > 0, Coset.Close (l.field.depth d) (lattice l) ((σ g x).lat (Fin.last _)) := by
  obtain ⟨d,hd,h⟩ := hx
  exact ⟨d,hd,c.close_of_tube _ _ _ h⟩

lemma bounded {x} (hx : exemplar g c x) {N} (hn : (lattice l).Bounded N) :
    (σ g x).Bounded N := by
  obtain ⟨d,hd,h⟩ := close hx
  exact (h.bounded_iff hd).mp hn

lemma pair_bounded {x : (q g).Pair} (hx : exemplar g c (υ g (x.string false)))
    {N} (hn : (lattice l).Bounded N) (s) : (x.string s).Bounded N := by
  have f := bounded hx hn
  cases s
  · exact f
  · apply Tags.String.bounded_iff_zero.mpr
    rw [← x.compat.2 0 0 (by simp)]
    exact Tags.String.bounded_iff_zero.mp f

private lemma dayK_le' (y : Day g) {d} (hd : 0 < d)
    (hy : Coset.Close (l.field.depth d) (lattice l) (y.lat (Fin.last _))) :
    l.dayK y ≤ J.unit _ _ _ _ := by
  rintro j ⟨t,ht,hj⟩
  apply l.field.mem_unit_of_close (lt_min hd ht)
  have yy : Coset.Close (l.field.depth (min d t)) (lattice l) (y.lat (Fin.last _)) :=
    hy.mono (Tags.depth_antitone (min_le_left ..))
  apply yy.trans
  apply ((hj.mono (min_le_right d _)).lat _).trans
  erw [Scope.dayShift,l.field.shift_lat]
  have h := yy.symm.smul (.refl _ (l.field.gauge j))
  rw [show Coset.mk l.field.W (l.field.gauge j) = l.field.gauge j • lattice l by
    change _ = Coset.mk _ (_ * 1)
    rw [mul_one]]
  exact h

lemma dayK_le {x} (hx : exemplar g c x)
    {y : Day g} (hy : Synch (Digit.logP p) y (σ g x)) :
    l.dayK y ≤ J.unit _ _ _ _ := by
  obtain ⟨d,hd,h⟩ := close hx
  exact dayK_le' y (lt_min hd (Digit.logP_pos p)) <|
    (h.mono (Tags.depth_antitone (min_le_left ..))).trans
      ((hy.symm.mono (min_le_right ..)).lat _)

variable (g)

/-- Finite poses through depth `log p`. -/
def Packs {I M : Type*} (pose : I → M → (Scene g).Strings) : Prop :=
  ∃ Z : Set (Scene g).Strings, Z.Finite ∧ ∀ i m, ∃ z ∈ Z,
    (Scene g).Near (.const (Digit.logP p)) (pose i m) z

def Matches (Y : Set (Day g)) (x : (Scene g).Strings) : Prop :=
  ∃ y ∈ Y, Synch (Digit.logP p) y (σ g x)

variable {g} {I M : Type*} {pose : I → M → (Scene g).Strings}

lemma Packs.of (f : M → (Scene g).Strings)
    (e : ∀ i m, pose i m = f m)
    {V} (hV : Set.Finite V)
    (h : ∀ m, ∃ v ∈ V, (Scene g).Near (.const (Digit.logP p)) (f m) (f v)) :
    Packs g pose := by
  refine ⟨_, hV.image f, fun i m => ?_⟩
  rw [e]
  obtain ⟨v,hv,h⟩ := h m
  exact ⟨_,⟨v,hv,rfl⟩,h⟩

lemma Packs.matches_all (r : Retags g) (h : Packs g pose) :
    ∃ Y : Set (Day g), Y.Finite ∧ ∀ i m, Matches g Y (pose i m) := by
  obtain ⟨Z,hZ,h⟩ := h
  choose y hy using fun z => r (σ g z)
  refine ⟨_, hZ.image y, fun i m => ?_⟩
  obtain ⟨z,hz,h⟩ := h i m
  exact ⟨_, ⟨z,hz,rfl⟩, (hy z).trans (h.symm ()).link⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gild

/-! ## Stencils -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open Set

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {I M : Type*}

/-- Being high on balls around finitely many endpoints suffices for earning at the
depth sweep through a given set. Same stencil works for multiple families of poses
(such as different integral base changes in coordinates). -/
structure Spangles (W : ℝ → Set C.Strings) (pose : I → M → C.Strings) : Prop where
  inside {d : ℝ} : 0 < d → W d ⊆ c.tube C t h d
  ball i m {d : ℝ} : 0 < d → C.ball (pose i m) d ⊆ W d
  stencil (B ε : ℝ) (he : 0 < ε) :
    ∃ V : Set M, V.Finite ∧ ∃ H > 0, ∀ D ≥ H, ∀ (i : I), ∀ κ ≤ B, ∀ u,
      c.Flicker C t h κ u → ∀ y ∈ Icc 0 B,
      (∀ m ∈ V, ∀ x ∈ C.ball (pose i m) D, (y+ε)*D ≤ u x) →
      ∀ d ∈ Ioc 0 D, ∀ x ∈ W d, y*d ≤ u x

variable {c C t h} {W : ℝ → Set C.Strings} {pose : I → M → C.Strings}

lemma Spangles.paradigm (g : c.Spangles C t h W pose)
    {d} (hd : 0 < d) {x} (hx : x ∈ W d) :
    c.Paradigm C t h x := ⟨d, hd, g.inside hd hx⟩

lemma Spangles.ball_paradigm (g : c.Spangles C t h W pose)
    {d} (hd : 0 < d) {i m x} (hx : x ∈ C.ball (pose i m) d) :
    c.Paradigm C t h x := g.paradigm hd (g.ball _ _ hd hx)

lemma Spangles.prod (g : c.Spangles C t h W pose)
    (hi : (univ : Set I).Finite) (B ε : ℝ) (he : 0 < ε) :
    ∃ V : Set (I × M), V.Finite ∧ ∃ H > 0, ∀ D ≥ H, ∀ (i : I), ∀ κ ≤ B, ∀ u,
      c.Flicker C t h κ u → ∀ y ∈ Icc 0 B,
      (∀ m, (i,m) ∈ V → ∀ x ∈ C.ball (pose i m) D, c.Paradigm C t h x → (y+ε)*D ≤ u x) →
      ∀ d ∈ Ioc 0 D, ∀ x ∈ W d, ∀ r ≤ d, y*r ≤ u x := by
  obtain ⟨V,hv,H,hH,st⟩ := g.stencil B ε he
  refine ⟨_, hi.prod hv, H, hH, ?_⟩
  intro D hD i κ hk u hu y hy hf d hd x hx r hr
  refine le_trans (mul_le_mul_of_nonneg_left hr hy.1) (st D hD i κ hk u hu y hy ?_ d hd x hx)
  intro m hm z hz
  exact hf m ⟨mem_univ _,hm⟩ z hz (g.ball_paradigm (hH.trans_le hD) hz)

lemma Spangles.mono (g : c.Spangles C t h W pose)
    {N : Type*} {pose' : I → N → C.Strings} (f : M → N)
    (hf : ∀ i m, pose' i (f m) = pose i m)
    (ball : ∀ i n {d : ℝ}, 0 < d → C.ball (pose' i n) d ⊆ W d) :
    c.Spangles C t h W pose' := by
  refine ⟨g.inside, ball, ?_⟩
  intro B ε he
  obtain ⟨V,hv,H,hH,st⟩ := g.stencil B ε he
  refine ⟨_, hv.image f, H, hH, ?_⟩
  intro D hD i κ hk u hu y hy hV
  exact st D hD i κ hk u hu y hy fun m hm x hx =>
    hV (f m) ⟨m,hm,rfl⟩ x ((hf i m).symm ▸ hx)

lemma Spangles.comp (g : c.Spangles C t h W pose)
    {I' : Type*} (f : I' → I) :
    c.Spangles C t h W (pose ∘ f) := by
  refine ⟨g.inside, fun i m => g.ball (f i) m, ?_⟩
  intro B ε he
  obtain ⟨V,hv,H,hH,st⟩ := g.stencil B ε he
  exact ⟨V,hv,H,hH,fun D hD i => st D hD (f i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

/-! ## Over a plaque -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Tags.String

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} (g : Rise l Unit)

open MulOpposite

abbrev record (x : (q g).Pair) := υ g (x.string false)
abbrev paradigm (c : (g.shape g.base).Center) (x : (q g).Pair) := exemplar g c (record g x)

variable (s : S.FanMap) (W : ℝ → Set (Scene g).Strings)

abbrev toll (D) (x : (q g).Pair) := s.toll l W D (record g x) x.label

variable {g s W}

lemma toll_mono {D E} (h : D ≤ E) (x : (q g).Pair) :
    toll g s W D x ≤ toll g s W E x :=
  letI := (l.setting Unit).action
  lens_mono_cap h

variable [HaveLocale]

include l in
lemma front_land : s.front ⊆ s.land := by
  let := l.action
  rw [← s.cart_land l, ← s.cart_front l]
  exact fun _ h => ((s.cart l).at_front l.geometry_OK h).mem

lemma pay {x D} (hd : 0 < D) (hx : record g x ∈ W D) (hf : x.label ∈ s.front) :
    toll g s W D x = D := by
  let := l.action
  let := (l.setting Unit).action
  refine le_antisymm (lens_le hd.le) (le_lens hd le_rfl 1 ?_ (by simpa using hx))
  rw [op_one,one_smul]
  exact ⟨_,hf,l.geometry_OK.blur_equivalence.refl _⟩

lemma sweep {x D r} (hr : 0 ≤ r) (hx : r < toll g s W D x) :
    ∃ w : l.Window, w.1 = 1 ∧ (x.window w).label ∈ s.front ∧
      ∃ d ∈ Ioc r D, record g (x.window w) ∈ W d := by
  let := l.action
  let := (l.setting Unit).action
  obtain ⟨d,h1,h2,j,⟨a,ha,hb⟩,hw⟩ := lens_lt_witness hr hx
  obtain ⟨v,hv⟩ := l.geometry_OK.blur_equivalence.symm hb
  refine ⟨(1,j (),v),rfl,?_,d,⟨h1,h2⟩,hw⟩
  change l.geometry.blur (op (j ()) • l.geometry.shift x.label 1) v ∈ s.front
  rw [l.geometry_OK.shift_one]
  exact hv.symm ▸ ha

variable (g s)

lemma tier (c : (g.shape g.base).Center) :
    ∃ N, ∀ x : (q g).Pair, x.label ∈ s.front → paradigm g c x → x.Tier N := by
  obtain ⟨a,ha⟩ := (lattice l).exists_bounded
  obtain ⟨b,hb⟩ := S.levels.exists_superset_of_isCompact (s.land_unram l).compact
  let n := max a.toNat b
  have h : a ≤ (n : ℤ) := by dsimp [n]; omega
  refine ⟨n, fun x hx h' => ⟨?_,pair_bounded h' (ha.weaken h)⟩⟩
  exact S.levels.subset (le_max_right ..)
    (hb (subset_closure (front_land (l:=l) hx)))

variable {g} {c : (g.shape g.base).Center}

lemma lit_reads {x} (hx : exemplar g c x) {y : Day g} (hy : Synch (Digit.logP p) y (σ g x))
    (i : Fin s.n) :
    letI := l.action
    (s.foot l i).Reads (l.dayK y) := by
  let := l.action
  apply InjOn.mono _ (s.foot_reads l i)
  exact fun _ h => ⟨h.1,dayK_le hx hy h.2.1,h.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
