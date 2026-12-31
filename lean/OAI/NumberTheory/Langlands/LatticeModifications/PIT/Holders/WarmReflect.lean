module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Twins
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Reflection of prices across a raw holder

The short lamp expense compares askew to the raw one, but **full**
lamp expense (directed defect length) matches exactly after scaling.
So priced inclusions used by Annual are equivalent to raw light inclusions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders

open Filter Pillar Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {U : UFrame I} {s : Station I}
variable {A B Y : I → Tokens} {m : I → Marker}
variable {X Z : Battery M} {a b : h.Cuts X} {l r : ∀ i, (p i).Cut (X i)}

theorem Shows.fullGap (d : h.Shows U a l) (e : h.Shows U b r) :
    ∀ᶠ i in U.f,
      (p i).factor * gap (l i) (r i) = gap (a i) (b i) / (h i).width := by
  filter_upwards [d,e] with i x y
  rw [← x.2.2, ← y.2.2]
  unfold gap
  rw [mul_sub, ← x.1.inf x.2.1 y.2.1]
  change (p i).factor * (len _).sb ((h i).showCut (a i)) -
    (p i).factor * (len _).sb ((h i).showCut (a i ⊓ b i)) = _
  rw [x.1.length x.2.1, x.1.length ((h i).shelf.inf x.2.1 y.2.1), ← sub_div]
  rfl

variable {σ H : Type} [AddCommGroup H] {O : Orchard σ} {q : Annual s p O H}

theorem Shows.price (d : h.Shows s.U a l) (e : h.Shows s.U b r)
    (pos : 0 < q.rate) (m) :
    ∀ᶠ i in s.U.f,
      q.rate * (@drop (q.shop i) _ (l i) (r i) / (q.cash m).unit i) =
      gap (a i) (b i) / (h.cash s m).unit i := by
  filter_upwards [d.fullGap e] with i hi
  have de : @drop (q.shop i) _ (l i) (r i) = gap (l i) (r i) := (gap_eq (l i) (r i)).symm
  have val : (q.cash m).unit i = s.unit m i / (p i).factor * q.rate := by
    simp only [Annual.cash,pos,ite_true,costCash]
    rw [ite_eq_left (div_pos (show 0 < s.unit m i from Scale.unit_pos ..) (p i).pos)]
  rw [de,val,cash_unit,div_mul_eq_div_div, mul_div_cancel₀ _ pos.ne',
    div_div_eq_mul_div,mul_comm _ (p i).factor,hi,div_mul_eq_div_div]

set_option backward.isDefEq.respectTransparency.types false in
theorem Shows.incl (d : h.Shows s.U a l) (e : h.Shows s.U b r) (pos : 0 < q.rate) :
    q.Incl m l r ↔ (h.cash s m).Light a b := by
  have f := d.price e pos m
  constructor
  · intro g
    have t := Filter.Tendsto.const_mul q.rate g
    rw [mul_zero] at t
    exact t.congr' f
  · intro g
    have t := Filter.Tendsto.div_const g q.rate
    rw [zero_div] at t
    apply t.congr'
    filter_upwards [f] with i hi
    rw [← hi,mul_div_cancel_left₀ _ pos.ne']

variable {t j : H} {d d' : O.Fee} {L R : h.Panel} {x : Button M Y}

abbrev carriers (x : Button M Y) : Battery M := fun i => (x i).carrier

abbrev mover (x : Button M Y) : StepOp Y (carriers x) := fun i => (x i).val

theorem Shows.carries_iff (u : h.Shows s.U (L.on A) (q.shelf t A d))
    (v : h.Shows s.U (R.on B) (q.shelf (t+j) B d')) (pos : 0 < q.rate) :
    (q.cash m).pays (q.cost x j t A B d d') 0 ↔
      h.Delivers (h.cash s m) A B (mover x) L R := by
  rw [delivers_iff]
  exact ((u.wr _).map (payment (mover x) A B)).incl (v.wr _) pos

theorem Shows.detects_iff (u : h.Shows s.U (L.on A) (q.shelf t A d))
    (v : h.Shows s.U (R.on B) (q.shelf (t+j) B d')) (pos : 0 < q.rate) :
    q.Incl m
        (fun i =>
          (q.G i).comap (Palet.plug (x i).val ((M.book i).mul (A i) (Y i) (B i)))
            ((q.G i).wr (q.shelf (t+j) B d' i) _))
        (fun i => (q.G i).wr (q.shelf t A d i) (x i).carrier) ↔
      h.Reports (h.cash s m) A B (mover x) L R :=
  ((v.wr _).comap (payment (mover x) A B)).incl (u.wr _) pos

theorem Frames.sal {P : Plate p} (f : h.Frames U L P) : L.Sal U := by
  classical
  let A := fun i =>
    if h' : ∃ a, ¬(h i).sal (L.cut i a) then h'.choose else ∅
  filter_upwards [f A] with i hi
  intro a
  by_contra hn
  have ex : ∃ a, ¬(h i).sal (L.cut i a) := ⟨a, hn⟩
  have l : (h i).sal (L.cut i (A i)) := hi.2.1
  rw [show A i = ex.choose by simp only [A,dite_eq_left ex]] at l
  exact ex.choose_spec l

theorem Shows.pushOne (d : h.Shows U a l) (t : ∀ᶠ i in U.f, h.translate 1 i = p.τ i) :
    h.Shows U (h.push 1 a) (fun i => ((p.τ i).app _).push (l i)) := by
  filter_upwards [d.push 1,t] with i hi ht
  rwa [← ht]


theorem push_top (h : Holders p) (X : Battery M) (t : ℝ) :
    h.push t (fun _ => ⊤) = h.line t X := by
  funext i
  rw [push, Mor.push_top, tau_range]
  rfl

theorem wr_line (h : Holders p) (X E : Battery M) (t : ℝ) :
    h.wr (h.line t X) E = h.line t _ := by
  rw [← push_top, ← push_wr, ← push_top]
  exact congrArg _ (funext fun _ => Palet.wr_top ..)

theorem Thick.wr {E : Battery M} {c : Cash U} (u : h.Thick c a) (v : h.Valid U) (rho : RankOne M U E) :
    h.Thick c (h.wr a E) := by
  obtain ⟨t,nn,x⟩ := u
  refine ⟨t,nn,?_⟩
  have z := light_wr v rho x
  rwa [wr_line] at z

/-- A raw reflection of a unary Annual. -/
structure Warm (h : Holders p) (q : Annual s p O H) (panel : O.Fee → h.Panel) : Prop where
  sound : O.Sound
  valid : q.Valid
  whole : q.Whole
  deep : h.Deep s.U
  tau : ∀ᶠ i in s.U.f, h.translate 1 i = p.τ i
  frame (a : O.Fee) : O.Valid a → h.Frames s.U (panel a) (q.plate 0 a)

variable {panel : O.Fee → h.Panel} (w : h.Warm q panel)
include w

theorem Warm.holder : h.Valid s.U := (w.frame _ .zero).valid

theorem Warm.sal (hd : O.Valid d) : (panel d).Sal s.U := (w.frame _ hd).sal

theorem Warm.post {u} (z : OrdMark s u A m) : q.Post 0 A m :=
  ⟨⟨w.whole.awake,(w.whole.white z.toMark).wide⟩, _,z⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.top (z : q.Post 0 A m) :
    (h.cash s m).Light (fun _ => ⊤) ((panel 0).on A) :=
  ((shows_top w.holder).incl (w.frame _ .zero A) w.valid.rate).1 (w.whole.start z)

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.anti (z : q.Post 0 A m) (hd : O.Valid d) (he : O.Valid d') (le : d ≤ d') :
    (h.cash s m).Light ((panel d').on A) ((panel d).on A) :=
  ((w.frame _ he A).incl (w.frame _ hd A) w.valid.rate).1
    ((w.valid.stock _ _ _ z).shelf.anti d d'
      (hd.tick w.sound z.ok.2) (he.tick w.sound z.ok.2) le)

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.lower (z : q.Post 0 A m) (hd : O.Valid d) :
    (h.cash s m).Light (h.push 1 ((panel d).on A)) ((panel (addC d q.W)).on A) :=
  (((w.frame _ hd A).pushOne w.tau).incl
    (w.frame _ (hd.shift w.sound w.valid.window.le) A) w.valid.rate).1
      ((w.valid.stock _ _ _ z).kill _ hd)

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.upper (z : q.Post 0 A m) (hd : O.Valid d) :
    (h.cash s m).Light ((panel (addC d q.W)).on A) (h.push 1 ((panel d).on A)) :=
  ((w.frame _ (hd.shift w.sound w.valid.window.le) A).incl
    ((w.frame _ hd A).pushOne w.tau) w.valid.rate).1 (w.whole.low z _ hd)

theorem Warm.shift (hd : O.Valid d) (n : ℕ) : O.Valid (addC d (n*q.W)) :=
  hd.shift w.sound (mul_nonneg n.cast_nonneg w.valid.window.le)

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.steps (z : q.Post 0 A m) (hd : O.Valid d) (n : ℕ) :
    (h.cash s m).Light (h.push n ((panel d).on A)) ((panel (addC d (n*q.W))).on A) ∧
    (h.cash s m).Light ((panel (addC d (n*q.W))).on A) (h.push n ((panel d).on A)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,push_zero,zero_mul,show addC d 0 = d from funext fun _ => add_zero _]
    exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    rw [Nat.cast_succ,← push_push n.cast_nonneg zero_le_one,add_mul,one_mul,
      show addC d (n*q.W+q.W) = addC (addC d (n*q.W)) q.W from
        funext fun _ => (add_assoc ..).symm]
    exact ⟨(light_push ih.1 _).trans (w.lower z (w.shift hd _)),
      (w.upper z (w.shift hd _)).trans (light_push ih.2 _)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.thick (z : q.Post 0 A m) (hd : O.Valid d) :
    h.Thick (h.cash s m) ((panel d).on A) := by
  obtain ⟨t,_,le⟩ := w.sound.bounded hd.mem
  obtain ⟨n,hn⟩ := exists_nat_gt (t/q.W)
  refine ⟨n,n.cast_nonneg,?_⟩
  rw [← push_top]
  refine (light_push (w.top z) _).trans ((w.steps z .zero n).1.trans
    (w.anti z hd (w.shift .zero n) ?_))
  intro a
  exact (le a).trans (((div_lt_iff₀ w.valid.window).mp hn).le.trans_eq (zero_add _).symm)

theorem Warm.dense (hd : O.Valid d) (u) : h.Dense s u (panel d) :=
  fun _ _ z => w.thick (w.post z) hd

theorem Warm.delivers (e : q.Earns x 0 d') (z : q.Post 0 A m) (z' : q.Post 0 B m)
    (L : Annual.Later s A Y B m) (hd : O.Valid d) (he : O.Valid (d+d')) :
    h.Delivers (h.cash s m) A B (mover x) (panel d) (panel (d+d')) := by
  have p : h.Shows s.U ((panel (d+d')).on B) (q.shelf (0+0) B (d+d')) := by
    rw [add_zero]
    exact w.frame _ he B
  exact ((w.frame _ hd A).carries_iff p w.valid.rate).1
    ((e.clears _ _ _ _ z (by rwa [add_zero]) L).carry _ hd he)

theorem Warm.reports (e : q.Detects x 0 d') (z : q.Post 0 A m) (z' : q.Post 0 B m)
    (L : Annual.Later s A Y B m) (hd : O.Valid d) (he : O.Valid (d+d')) :
    h.Reports (h.cash s m) A B (mover x) (panel d) (panel (d+d')) := by
  have p : h.Shows s.U ((panel (d+d')).on B) (q.shelf (0+0) B (d+d')) := by
    rw [add_zero]
    exact w.frame _ he B
  exact ((w.frame _ hd A).detects_iff p w.valid.rate).1
    (e _ _ _ _ z (by rwa [add_zero]) L _ hd he)

theorem Warm.base (e : q.Earns x 0 d') (z : q.Post 0 A m) (z' : q.Post 0 B m)
    (L : Annual.Later s A Y B m) (he : O.Valid d') :
    h.Delivers (h.cash s m) A B (mover x) ⊤ (panel d') := by
  have t := w.delivers e z z' L .zero (by rwa [zero_add])
  rw [zero_add] at t
  exact t.lower w.holder e.rank (w.top z)

set_option backward.isDefEq.respectTransparency.types false in
theorem Warm.listens (u : RankOne M s.U (carriers x)) (e : q.Detects x 0 d')
    (z : q.Post 0 A m) (z' : q.Post 0 B m) (L : Annual.Later s A Y B m)
    (hd : O.Valid d) (he : O.Valid (d+d')) :
    h.Listens (h.cash s m) A B (mover x) (panel d) (panel (d+d')) := by
  refine listens_nat w.deep ((w.thick z hd).wr w.holder u)
    ((w.thick z' he).wr w.holder u) ?_
  intro n
  have ew (p : h.Panel) (A E) : p.withWr A E = h.wr (p.on A) E := rfl
  rw [ew,ew,push_wr,push_wr]
  refine (light_check _ (light_wr w.holder u (w.steps z' he n).1)).trans ?_
  refine Cash.Light.trans ?_ (light_wr w.holder u (w.steps z hd n).2)
  have g : addC (d+d') (n*q.W) = addC d (n*q.W) + d' :=
    funext fun _ => add_right_comm ..
  rw [g]
  exact w.reports e z z' L (w.shift hd n) (g ▸ w.shift he n)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders
