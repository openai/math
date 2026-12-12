module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Isometry
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct

/-!
# Series pair arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ShiftedLattice

variable {ι : Type} {s : Season ι} (m : Model s)

namespace Series
variable {X Y Z : ThermalReg s.thermalScale} (p p' : Series s X) (q q' : Series s Y)
  (r : Series s Z)

variable [Sound]

lemma lat_prod :
    (p.prod q).lat m = ((p.rep m).prodR (q.rep m)).lat := by
  symm
  refine Rep.eq_track (fun j => ?_)
  change ((p.broadcast m j).pp.prod (q.broadcast m j).pp).Track
    ((p.prod q).broadcast m j).pp _
  rw [broadcast_prod]
  exact PP.track_gens ..

lemma lat_swap :
    ((p.prod q).relabel (fun _ => .prodComm ..)).lat m = (q.prod p).lat m := by
  rw [lat_relabel, lat_prod, lat_prod, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_swap ..) _

lemma lat_unit_right (a : ℝ) :
    ((p.prod (wire unitR a)).relabel (fun _ => .prodPUnit ..)).lat m = p.lat m := by
  rw [lat_relabel, lat_prod, MatrixIso.act, ← Rep.rescale_lat, rep_wire, lat]
  exact Rep.push_track (fun _ => PP.track_unit_right ..) _

variable [HasInterchange]

lemma lat_assoc :
    (((p.prod q).prod r).relabel (fun _ => .prodAssoc ..)).lat m =
    (p.prod (q.prod r)).lat m := by
  have l : ((p.prod q).prod r).lat m =
      (((p.rep m).prodR (q.rep m)).prodR (r.rep m)).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_right ..) (Rep.accurate_gen_right ..)
      (lat_prod m p q) rfl
  have k : (p.prod (q.prod r)).lat m =
      ((p.rep m).prodR ((q.rep m).prodR (r.rep m))).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..)
      rfl (lat_prod m q r)
  rw [lat_relabel, l, k, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_assoc ..) _

lemma call_prod_left :
    call ((p.prod q).lat m) ((p.prod q').lat m) = call (q.lat m) (q'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_left ..

lemma call_prod_right :
    call ((p.prod q).lat m) ((p'.prod q).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_right ..

lemma same_prod_right :
    Same ((p.prod q).lat m) ((p'.prod q).lat m) ↔ Same (p.lat m) (p'.lat m) := by
  unfold Same Thin
  rw [call_prod_right, call_prod_right]

variable {m p p' q q'}

lemma prod_lat_congr (h : p.lat m = p'.lat m) (k : q.lat m = q'.lat m) :
    (p.prod q).lat m = (p'.prod q').lat m := by
  rw [lat_prod, lat_prod]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..) h k

lemma same_prod (h : Same (origin m.W (m.post X)) (p.lat m))
    (k : Same (origin m.W (m.post Y)) (q.lat m)) :
    Same (origin m.W (m.post (X ◇ Y))) ((p.prod q).lat m) := by
  rw [lat_prod]
  change Same (origin _ ((m.post X).toReg.prod (m.post Y).toReg)) _
  rw [← Rep.prodR_origin]
  exact Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) (Rep.accurate_gen_left ..) h k

lemma lat_cell_prod [HasCellAction] {x : Cell m.W (m.post X)} {y : Cell m.W (m.post Y)}
    (hx : p.lat m = x.val) (hy : q.lat m = y.val) :
    (p.prod q).lat m = (x ⊠ y).val := by
  obtain ⟨p', hp, ex⟩ := x.small
  obtain ⟨q', hq, ey⟩ := y.small
  rw [lat_prod, Cell.pack_val _ _ hp hq ex.symm ey.symm, ← Rep.rescale_lat]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (hp.accurate hq)
    (hx.trans ex.symm) (hy.trans ey.symm)

end Series

/-! ## Changing taps at finite level -/

open Matrix

/-- Send a generator to the network for a second, implementing
the first as right-multiple of the second. -/
def Routes {X : Type} (t c : ℝ) (g h : Gen X) : Prop :=
  ∃ E : Matrix h.portLayout.port g.portLayout.port ℂ,
    Cost t g.portLayout h.portLayout E c ∧ h.mat * E = g.mat

namespace Tile
variable {X Y : Type}

/-- Two-way zero-cost conversion. -/
def Echo (p q : Tile X) : Prop :=
  p.pay = q.pay ∧ ∀ t, Routes t 0 p.gen q.gen ∧ Routes t 0 q.gen p.gen

lemma play_routes {p q : Tile X} {t c : ℝ} (hp : p.pay = q.pay)
    (h : Routes t c p.gen q.gen) : Routes t c (p.player t) (q.player t) := by
  obtain ⟨e, he, hx⟩ := h
  refine ⟨e, he, ?_⟩
  change (q.factor t • q.gen.mat) * e = p.factor t • p.gen.mat
  rw [Matrix.smul_mul, hx, factor, factor, hp]

lemma Echo.symm {p q : Tile X} (h : p.Echo q) : q.Echo p :=
  ⟨h.1.symm, fun t => (h.2 t).symm⟩

lemma echo_iso (p q : Tile X)
    (e : p.gen.portLayout.port ≃ q.gen.portLayout.port)
    (hl : p.gen.portLayout.net.Local q.gen.portLayout.net e)
    (hp : p.pay = q.pay)
    (hm : ∀ x i, q.gen.mat x (e i) = p.gen.mat x i) :
    p.Echo q := by
  classical
  refine ⟨hp, fun t => ?_⟩
  have hc := Cost.probe t e.injective hl
  constructor
  · exact ⟨_, hc.transpose, (mul_probe ..).trans (Matrix.ext hm)⟩
  · refine ⟨_, hc, ?_⟩
    apply Matrix.ext
    intro x j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [mul_apply, probe_apply, hm]

lemma Echo.wing [Fintype X] {p q : Tile X} (h : p.Echo q) (c : Config X) :
    (p.wing c).Echo (q.wing c) := by
  have step {p q : Tile X} {t : ℝ} (hr : Routes t 0 p.gen q.gen) :
      Routes t 0 (p.wing c).gen (q.wing c).gen := by
    obtain ⟨e, he, hx⟩ := hr
    refine ⟨e, he, ?_⟩
    change (c.walsh * q.gen.mat) * e = c.walsh * p.gen.mat
    rw [Matrix.mul_assoc, hx]
  exact ⟨h.1, fun t => (h.2 t).imp step step⟩

variable [Fintype X] [Nonempty X]

lemma echo_diag (c : Config X) (a : ℝ) : (signed c a a).Echo (wire X a) := by
  rw [signed, ite_eq_left le_rfl]
  classical
  refine ⟨by simp [curtain, wire], fun t => ?_⟩
  have hc := Cost.probe t (m := (wire X a).gen.portLayout) (n := (curtain X a a).gen.portLayout)
    (f := fun x => (x,x)) (fun _ _ h => congrArg Prod.fst h) (fun _ _ _ h => ⟨h,h⟩)
  change Routes t 0 _ (Gen.wire a X) ∧ Routes t 0 (Gen.wire a X) _
  constructor
  · refine ⟨_, hc, ?_⟩
    rw [Gen.wire_mat, Matrix.one_mul]
    exact Matrix.ext fun x p => by
      rw [probe_apply, curtain_mat]; split_ifs with h k k
      · rfl
      · exact (k h.symm).elim
      · exact (h k.symm).elim
      · rfl
  · refine ⟨_, hc.transpose, ?_⟩
    rw [mul_probe, Gen.wire_mat]
    apply Matrix.ext
    intro x y
    simp [curtain_mat, Matrix.one_apply, eq_comm]

lemma echo_wing_wire (c : Config X) (a : ℝ) : ((wire X a).wing c).Echo (wire X a) := by
  classical
  refine ⟨rfl, fun t => ?_⟩
  have hc := Cost.atom t a (c.walsh_norm_le)
  constructor
  · refine ⟨_, hc, ?_⟩
    exact (Matrix.one_mul c.walsh).trans (Matrix.mul_one c.walsh).symm
  · refine ⟨_, hc, ?_⟩
    exact (congrArg (· * c.walsh) (Matrix.mul_one c.walsh)).trans c.walsh_mul

variable [Fintype Y] [Nonempty Y]

lemma echo_curtain_rows (e : X ≃ Y) (a b : ℝ) :
    ((curtain X a b).rows e.symm).Echo (curtain Y a b) := by
  classical
  refine echo_iso _ _ (e.prodCongr e)
    (fun _ _ _ h => ⟨fun k => congrArg e (h.1 k), fun k => congrArg e (h.2 k)⟩) ?_ ?_
  · simp only [rows, curtain, Fintype.card_congr e]
  · intro y p
    obtain ⟨x, rfl⟩ := e.surjective y
    change _ = (curtain X a b).gen.mat (e.symm (e x)) p
    rw [e.symm_apply_apply, curtain_mat, curtain_mat]
    change (if (e.prodCongr e) p = (e.prodCongr e) (x,x) then _ else _) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]

omit [Nonempty X] [Nonempty Y] in
lemma rows_wing (p : Tile X) (c : Config X) (d : Config Y) (e : X ≃ Y)
    (he : ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    (p.wing c).rows e.symm = (p.rows e.symm).wing d := by
  unfold wing rows push
  congr 1
  refine gen_ext rfl ?_
  apply heq_of_eq
  apply Matrix.ext
  intro y i
  change (c.walsh * p.gen.mat) (e.symm y) i =
    (d.walsh * p.gen.mat.submatrix e.symm id) y i
  rw [mul_apply, mul_apply, ← Equiv.sum_comp e (fun z : Y => d.walsh y z * _)]
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [he]

lemma echo_signed_rows (c : Config X) (d : Config Y) (e : X ≃ Y)
    (a b : ℝ) (he : b < a → ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    ((signed c a b).rows e.symm).Echo (signed d a b) := by
  unfold signed
  split
  · exact echo_curtain_rows ..
  · next h =>
      rw [rows_wing _ c d e (he (not_le.mp h))]
      exact (echo_curtain_rows ..).wing _

lemma echo_prod_curtain (a b : ℝ) :
    ((curtain X a b).prod (curtain Y a b)).Echo (curtain (X × Y) a b) := by
  classical
  refine echo_iso _ _ (.prodProdProdComm X X Y Y)
    (fun _ _ _ h => ⟨fun k => Prod.ext (h.1.1 k) (h.2.1 k),
      fun k => Prod.ext (h.1.2 k) (h.2.2 k)⟩) ?_ ?_
  · simp only [prod, curtain, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity : (Fintype.card X : ℝ) ≠ 0)
        (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
    ring
  · rintro ⟨x,y⟩ ⟨⟨u,w⟩,v,z⟩
    change X at u w; change Y at v z
    change (curtain (X × Y) a b).gen.mat _ ((u,v),(w,z)) =
      (curtain X a b).gen.mat x _ * (curtain Y a b).gen.mat y _
    simp [curtain_mat]
    split_ifs <;> grind

omit [Nonempty X] [Nonempty Y] in
lemma wing_prod (p : Tile X) (q : Tile Y) (c : Config X) (d : Config Y) :
    (p.prod q).wing (c.prod d) = (p.wing c).prod (q.wing d) := by
  unfold wing
  generalize_proofs h
  revert h
  rw [Config.walsh_prod]
  intro h
  exact (prod_push ..).symm

lemma echo_prod_signed (c : Config X) (d : Config Y) (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).Echo (signed (c.prod d) a b) := by
  unfold signed
  split
  · exact echo_prod_curtain ..
  · rw [← wing_prod]
    exact (echo_prod_curtain ..).wing _

end Tile

lemma routes_lit {W : Env ι} {X : Reg ι} {g h : ∀ i, Gen (X i)}
    {dg rg dh rh} {c : ι → ℝ} (hc : W.Mild (fun i => c i / W.eps i))
    (hr : ∀ᶠ i in W.U, Routes (W.t i) (c i) (g i) (h i)) :
    (Rep.ofGen (d := X.bulk) (W := W) X g dg rg).Lit (Rep.ofGen X h dh rh) 1 := by
  refine ⟨c, hc, hr.mono fun i hi => ?_⟩
  obtain ⟨e, he, hx⟩ := hi
  refine ⟨e, he, ?_⟩
  change (g i).pp.Action (h i).pp 1 e
  intro v x hv
  rw [PP.sol_pp, Matrix.one_mulVec, Matrix.mulVec_mulVec, hx]
  exact (PP.sol_pp ..).mp hv

namespace Series
variable [Sound] {X Y : ThermalReg s.thermalScale}

lemma lat_le_of_routes {p q : Series s X}
    {c : m.κ → ℝ} (hc : m.W.Mild (fun j => c j / m.W.eps j))
    (h : ∀ᶠ j in m.W.U, Routes (m.W.t j) (c j) (p.broadcast m j) (q.broadcast m j)) :
    p.lat m ≤ q.lat m :=
  (routes_lit hc h).lat_le

lemma lat_echo {p q : Series s X}
    (h : ∀ i, (p.tile i).Echo (q.tile i)) : p.lat m = q.lat m := by
  have step {p q : Series s X} (h : ∀ i, (p.tile i).Echo (q.tile i)) :
      p.lat m ≤ q.lat m := by
    refine lat_le_of_routes m (c := fun _ => 0) ?_ (.of_forall fun j => ?_)
    · simpa using m.W.mild_const 0
    exact Tile.play_routes (h _).1 ((h _).2 _).1
  exact le_antisymm (step h) (step fun i => (h i).symm)

variable (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))

lemma lat_diag (a : ℝ) : (signed c a a).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_diag ..

lemma lat_prod_signed (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).lat m =
    (signed (fun i => (c i).prod (d i)) a b).lat m :=
  lat_echo m fun _ => Tile.echo_prod_signed ..

lemma lat_wing_wire (a : ℝ) : ((wire X a).wing c).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_wing_wire ..

omit [Sound] in
lemma signed_tile_le {a b : ℝ} (h : a ≤ b) (i) :
    (signed c a b).tile i = Tile.curtain (X i) (a * s.eps i) (b * s.eps i) :=
  ite_eq_left (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

omit [Sound] in
lemma signed_le (c' : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    signed c a b = signed c' a b :=
  ext' fun i => (signed_tile_le c h i).trans (signed_tile_le c' h i).symm

omit [Sound] in
lemma wing_signed {a b : ℝ} (h : a < b) : (signed c a b).wing c = signed c b a := by
  refine ext' fun i => ?_
  change ((signed c a b).tile i).wing _ = _
  rw [signed_tile_le c h.le]
  symm
  exact ite_eq_right (mul_lt_mul_of_pos_right h (s.eps_pos i)).not_ge

lemma lat_wing_signed (a b : ℝ) :
    ((signed c a b).wing c).lat m = (signed c b a).lat m := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [wing_signed c h]
  · rw [wing_lat_congr m (lat_diag m c _) c, lat_diag, lat_wing_wire]
  · rw [← wing_signed c h, lat_wing_wing]

lemma lat_relabel_signed (e : ∀ i, X i ≃ Y i) {a b : ℝ}
    (he : b < a → ∀ i x y, (d i).walsh (e i x) (e i y) = (c i).walsh x y) :
    ((signed c a b).relabel e).lat m = (signed d a b).lat m :=
  lat_echo m fun i => Tile.echo_signed_rows _ _ _ _ _ fun h =>
    he ((mul_lt_mul_iff_left₀ (s.eps_pos i)).mp h) i

end Series

lemma walsh_reindex {X Y : Type} [Fintype X] [Fintype Y]
    (c : Config X) (d : Config Y) (h : c.n = d.n) :
    ∃ e : X ≃ Y, ∀ x y, d.walsh (e x) (e y) = c.walsh x y := by
  obtain ⟨n,f⟩ := c; obtain ⟨n',g⟩ := d
  change n = n' at h; subst n'
  refine ⟨f.trans g.symm, fun x y => ?_⟩
  rw [← (Config.mk n g).walsh_bits, ← (Config.mk n f).walsh_bits]
  simp
