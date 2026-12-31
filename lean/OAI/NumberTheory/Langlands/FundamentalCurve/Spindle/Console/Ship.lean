module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Wing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Move
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rope.Lands

/-!
# Packet rope and Boat bridges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

open Wing

abbrev Sea (I G : Type) := Option (I → TimeGroup G)

variable (a) (j : I → ℝ) (z : Sea I G)

abbrev send (i : I) := shipping D c.v j z i
abbrev rot (i : I) := rotateShip D c.v j z i

def route (i : I) : Hop (c.rot j z i) :=
  match z with
  | none => (Hop.based (air D)).seq (Hop.charge c.v (j i))
  | some z => (Hop.based (tx D (z i))).seq
      ((Hop.based (air D)).seq (Hop.charge c.v ((z i).scale * j i)))

omit [Serre.Available] in
theorem route_good (i : I) : (c.route j z i).Good := by
  cases z with
  | none => exact (Hop.good_based _).seq (Hop.good_charge ..)
  | some z => exact (Hop.good_based _).seq ((Hop.good_based _).seq (Hop.good_charge ..))

abbrev packet : Rope (amber U R X) :=
  ⟨fun i => (c.route j z i).post (a.station i)⟩

variable {a j}

theorem packet_eq (e : a.c = j) : c.packet a j z = (a.run z).rope c.v := by
  subst j
  unfold packet rope
  congr 1
  funext i
  cases z <;> simp only [route]
  · erw [Hop.post_seq, Hop.post_charge]
    rfl
  · erw [Hop.post_seq, Hop.post_seq, Hop.post_charge]
    rfl

omit [R.NeutralTensor] in
private theorem wins_resp {X : Raw U R} {x y : Rope X} (e : y = x)
    {p : y.Cuts} {q : x.Cuts} {K} (h : x.Wins q K) (k : p ≍ q) : y.Wins p K := by
  cases e; cases k; exact h

variable {z}

theorem dispatch [U.CI] (h : a.Valid) (e : a.c = j) (k : Paced U z)
    {K} (cl : ClearCut (X := X) K) (p : Feed a) (w : c.Wins p K) :
    (c.packet a j z).Wins (fun i => (c.send j z i).g.sub (p i)) K := by
  cases z with
  | none => exact wins_resp (c.packet_eq _ e) w HEq.rfl
  | some z =>
    obtain ⟨r,t⟩ := k
    apply wins_resp (c.packet_eq (some z) e) (c.wins_drift h t (Scan.moved_fixed D cl z) p w)
    apply heq_of_eq
    funext i
    exact AF.Exact.seq_sub (tx D (z i)).exactG (air D).g _

variable (a b j z)

theorem packet_plus (i) :
    Tie ((c.packet (a.plus b) j z).cable i)
      (((c.packet a j z).plus (c.packet b j z)).cable i)
      ((c.send j z i).g.bipIso ..).hom :=
  (((c.route_good j z i).plus (a.station i) (b.station i)).seq
    (tie (Relay.outside_plus ..).symm)).atMap (Mor.seq_aid _)

abbrev wing (P : Clear U R) := a.tensor (Port.idle D P)

theorem packet_ride (P : Clear U R) (i) :
    Tie ((c.packet (wing a P) j z).cable i)
      (((c.packet a j z).tensor (Port.lawn P)).cable i)
      ((c.rot j z i).gen (a.y i) (P.rep i)) :=
  (((c.route_good j z i).ride (a.station i) (P.rep i)).seq
    (tie (Relay.outside_tensor ..).symm)).atMap (Mor.seq_aid _)

variable {a b j z}

omit [R.NeutralTensor] in
private theorem wins_tie {X : Raw U R} {x y : Rope X} {p q K}
    (h : x.Wins p K) {f : ∀ i, Mor (x.B i).gen (y.B i).gen} (k : ∀ i, Tie (x.cable i) (y.cable i) (f i))
    (w : ∀ i, (f i).push (p i) = q i) : y.Wins q K := by
  choose e r s using k
  have m := h.link r
  simp_rw [s,w] at m
  exact m

omit [R.NeutralTensor] in
private theorem wins_rel {X Y : Raw U R} {x x' : Rope X} {y y' : Rope Y}
    (r : ∀ i, RelA (x.B i).gen (y.B i).gen) {K} (h : (x.plus y).Wins (fun i => (r i).sb) K)
    {f : ∀ i, Mor (x.B i).gen (x'.B i).gen}
    {g : ∀ i, Mor (y.B i).gen (y'.B i).gen}
    (k : ∀ i, Tie (x.cable i) (x'.cable i) (f i))
    (l : ∀ i, Tie (y.cable i) (y'.cable i) (g i)) :
    (x'.plus y').Wins (fun i => ((f i).asRel.flip ≫ᵣ r i ≫ᵣ (g i).asRel).sb) K := by
  refine wins_tie h (f := fun i => bip.map (f i) (g i)) ?_ ?_
  · intro i
    obtain ⟨e,u,p⟩ := k i
    obtain ⟨d,v,q⟩ := l i
    exact (tie (u.plus v)).atMap (by rw [← p,← q]; rfl)
  · intro i
    rw [← RelA.prod_push]
    rw [RelA.run_asRel_prod, RelA.asRel_push]

variable [U.CI]

theorem dispatch_rel (h : a.Valid) (k : b.Valid) (e : a.c = j) (d : b.c = j)
    {K} (cl : ClearCut (X := bip X Y) K) :
    ∃ r : ∀ i, RelA (a.y i).gen (b.y i).gen, ∀ z, Paced U z →
      ((c.packet a j z).plus (c.packet b j z)).Wins
        (fun i => ((c.send j z i).g.relMap (r i)).sb) K := by
  have v := c.plus h k (e.trans d.symm)
  obtain ⟨p,w⟩ := c.plain_wins v (Scan.clear_plain D cl)
  refine ⟨fun i => RelA.ofSb (p i), fun z hz =>
    wins_tie (c.dispatch v e hz cl p w) (c.packet_plus a b j z) (fun i => ?_)⟩
  erw [AF.sb_relMap, RelA.sb_ofSb]
  rfl

variable {P Q : Clear U R}

theorem dispatch_ride (h : a.Valid) (k : b.Valid) (e : a.c = j) (d : b.c = j)
    {K} (cl : ClearCut (X := bip (X ⊗ₒ P) (Y ⊗ₒ Q)) K) :
    ∃ r : ∀ i, RelA ((wing a P).y i).gen ((wing b Q).y i).gen, ∀ z, Paced U z →
      (((c.packet a j z).tensor (lawn P)).plus ((c.packet b j z).tensor (lawn Q))).Wins
        (fun i => ((c.rot j z i).rotate (a.y i) (b.y i) (P.rep i) (Q.rep i) (r i)).sb) K := by
  obtain ⟨r,w⟩ := c.dispatch_rel (c.tensor h (c.idle P)) (c.tensor k (c.idle Q))
    ((funext fun i => add_zero (a.c i)).trans e)
    ((funext fun i => add_zero (b.c i)).trans d) cl
  exact ⟨r, fun z hz => wins_rel _ (w z hz) (c.packet_ride a j z P) (c.packet_ride b j z Q)⟩

abbrev store : Store c.l D := ⟨c.form⟩

omit [U.CI] in
theorem passage {u} (e : a.c = j) (h : c.store.Suits u (a.run z)) :
    ∃ d, (c.packet a j z).Lands c.l u d := by
  rw [c.packet_eq z e]
  exact Rope.Calm.bridge _ _ (h.2.trans (c.form_eq h.1))

omit [U.CI] in
theorem grass {u} (h : c.store.Suits u (.idle D X)) :
    ∃ d, (lawn X).Lands c.l u d :=
  (lawn_calm X).bridge _ (h.2.trans (c.idle_rule X).2)

def house : House c.l D c.v where
  toStore := c.store
  bridge _ e _ h := (c.passage e h).choose
  lawn h := (c.grass h).choose

omit [U.CI] in
theorem house_lands (ha : a.Valid) (e : a.c = j) (k : Paced U z)
    {u} (h : c.store.Suits u (a.run z)) :
    (c.packet a j z).Lands c.l u (c.house.bridge ha e k h) :=
  (c.passage e h).choose_spec

omit [U.CI] in
theorem lawn_lands {u} (h : c.store.Suits u (.idle D X)) :
    (lawn X).Lands c.l u (c.house.lawn h) :=
  (c.grass h).choose_spec

theorem house_valid : c.house.Valid where
  has a h := by
    obtain ⟨u,e⟩ := (h.calm c.v).exists_boat c.l
    exact ⟨u,h,e.trans (c.form_eq h).symm⟩
  degree _ := c.degree
  plus _ _ h k e := (c.plus_rule h k e).2
  tensor _ _ h k := (c.tensor_rule h k).2
  unit := c.unit
  lawn_cut h x y := ((c.lawn_lands h).cut x y).trans (by rw [lawn_cut])
  lawn_tensor_cut := by
    intro X Y _ _ h k x y
    refine (((c.lawn_lands h).tensor (c.lawn_lands k)).cut x y).trans ?_
    have w : ((lawn X).tensor (lawn Y)).cut x = (lawn (X ⊗ₒ Y)).cut x :=
      (show ∀ (A B : Rope (amber U R (X ⊗ₒ Y))), A = B → ∀ p q, p ≍ q →
        A.cut p = B.cut q from by rintro _ _ rfl _ _ e; cases e; rfl)
      _ _ (lawn_tensor X Y) x x HEq.rfl
    erw [w,lawn_cut]
    rfl
  relation _ _ ha hb _ ea eb _ cl _ := by
    obtain ⟨r,t⟩ := c.dispatch_rel ha hb ea eb cl
    refine ⟨r,?_⟩
    intro z hz _ _ h k _ u
    exact (c.house_lands ha ea hz h).lifts (c.house_lands hb eb hz k) (t z hz) u
  spectator _ _ ha hb _ ea eb _ cl _ := by
    obtain ⟨r,t⟩ := c.dispatch_ride ha hb ea eb cl
    refine ⟨r,?_⟩
    intro z hz _ _ _ _ h k h' k' _ u
    exact ((c.house_lands ha ea hz h).tensor (c.lawn_lands h')).lifts
      ((c.house_lands hb eb hz k).tensor (c.lawn_lands k')) (t z hz) u

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
