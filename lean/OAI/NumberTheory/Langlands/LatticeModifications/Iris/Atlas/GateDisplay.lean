module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Filament
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reveal

/-!
# Gate display

Issue a beam from a gate pulse at a satellite filament.
Once given a matching input filament, wind the pair tariff through the
stitch. Its signal on years shows literally the priced loss in the pulse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter Custodian PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {s : Station I} {Z C : Type}
  {F G : Filament I}

namespace Atlas

variable (A : Atlas s h)

abbrev beam (p : GatePulse (A.wire G)) : Beam M G.a :=
  ⟨p.D.wire,p.E.wire,p.val⟩

abbrev meter (g : Country Z C) (z : Booklet h A.b (Z × Z)) (a : ℝ) : BeamTest L C where
  W := A.W
  τ i t := (h i).alpha (A.d.scale i * t)
  plate c N := (z.panel A.D.epoch (g.mark c a N)).screen

variable {A}

lemma sized (k : A.Valid) (p : GatePulse (A.wire G)) {u : ℝ}
    (hp : Powered (A.wire G) u p.D p.E) :
    (A.beam p).Sized s.U (fun i => u * s.unit G.m i) := by
  filter_upwards [k.instruments.live, hp.battery.rank, hp.unit, hp.rank]
    with i v d e b
  rw [← v.rank, ← v.rank]
  exact ⟨d,b.trans (e.trans (one_div _))⟩

lemma plug (p : GatePulse (A.wire G)) (i : I) :
    (A.beam p).plug i (F.a i) =
      p.plug (A.wire F) i ≫ₐ ((A.stitch F G).m i) ▷ₐ _ := by
  rw [GatePulse.plug, Mor.seq_assoc]
  rfl

variable (g : Country Z C) (z : Booklet h A.b (Z × Z))

set_option backward.isDefEq.respectTransparency.types false in
private lemma mask_deep (k : A.Valid) (u : (A.stitch F G).Iso) (a N : ℝ) :
    ∀ᶠ i in s.U.f, ∀ c : C, ∃ P,
      ((A.joint z F G).mask g c a N ⊔ (A.wire F * A.wire G).slice A.W) i =
          (h i).c.comap ((A.stitch F G).m i) P ∧
      (h i).showCut P =
        ((A.meter g z a).plate c N).cut i (F.a i ∪ G.a i) ⊔ (L i).deep _ := by
  let X := A.wire F * A.wire G
  let w := A.stitch F G
  let J := fun i => F.a i ∪ G.a i
  let H := word s.U h A.W J X.unit
  have eq : ∀ᶠ i in s.U.f, w.unwind (X.slice A.W) i = H.slice A.W i := by
    rw [Cord.slice, Bobbin.unwind_delay]
    filter_upwards [u.unwind_top] with i hi
    rw [Holders.push, hi, Cord.slice, Cord.delay, Bobbin.scale]
    rfl
  filter_upwards [eq, u.seen, k.instruments.live] with i hi v l c
  refine ⟨(z.panel A.D.epoch (g.mark c a N)).cut i _ ⊔ H.slice A.W i, ?_, ?_⟩
  · rw [← hi, Palet.comap, v.epic.pull_sup, Bobbin.unwind, Palet.map, v.monic.pull_push]
    rfl
  · rw [l.sup (l.sal _) (l.sal _), show_slice H k.instruments.pos l]
    rfl

variable [GeneralizedBooleanAlgebra C] {Ω : C}
variable (k : A.Valid) (u : (A.stitch F G).Iso)
include k u

lemma bad (p : GatePulse (A.wire G)) (π : Finpartition Ω) (a N b : ℝ) :
    ∀ᶠ i in s.U.f,
      (h i).showCut (p.bad g (A.joint z F G) π a N A.W b i) =
      (A.beam p).bad (A.meter g z a) i (F.a i) π.parts N b := by
  filter_upwards [mask_deep g z k u a N,k.instruments.live] with i hi l
  rw [GatePulse.bad, Cord.peel, l.pull _ (l.sal _), Finset.inf_apply, l.finmeet, Beam.bad]
  apply congrArg
  apply Finset.inf_congr rfl
  intro c _
  obtain ⟨P,ep,es⟩ := hi c
  rw [Cord.pre, Cord.frame, Cord.rect, ep, ← es, plug]
  exact l.pull_framed ..

set_option backward.isDefEq.respectTransparency.types false in
lemma score (p : GatePulse (A.wire G)) (hp : Tariff.Battery p.D)
    (π : Finpartition Ω) (a N b : ℝ) :
    (A.wire F * p.D).loss ⊤ (p.bad g (A.joint z F G) π a N A.W b) =
      Bud.lot s.U (fun i =>
        A.W * ((A.beam p).score (A.meter g z a) i (F.a i) π.parts N b / s.unit F.m i)) := by
  apply Bud.lot_congr
  filter_upwards [bad g z k u p π a N b, hp.one, k.instruments.live] with i hi d l
  have hunit : (A.wire F * p.D).unit i = s.unit F.m i :=
    (congrArg (s.unit F.m i * ·) d).trans (mul_one _)
  rw [Beam.score, ← hi, l.score, hunit]
  exact scale_price

lemma shines (p : GatePulse (A.wire G)) {a δ x : ℝ} {g : Country Z C}
    {t : Tariff Z (A.wire F)} {q : Tariff Z (A.wire G)}
    (bright : p.Bright g q Ω δ a)
    (ready : GateReady g a x t q (A.joint z F G)) :
    (A.beam p).Shines (A.meter g z a) s.U (s.unit F.m) F.a Ω ((1-δ)*g.gross x) := by
  intro b hb hbW ε he
  have w := k.instruments.pos
  have v := half_pos (mul_pos w he)
  filter_upwards [bright.shines x t _ ready A.W b _ hb hbW v] with N hn π
  specialize hn π
  rw [score g z k u p bright.powered.battery, Desk.bill, ← Bud.lot_const,
    Bud.lot_le] at hn
  filter_upwards [hn _ v] with i hi
  apply le_of_mul_le_mul_left _ w
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ w.ne']
  linarith only [hi]

omit u in
theorem beaming [Visibility]
    {S T : Finset ℕ} {H J : Qty} {K δ a y : ℝ}
    (sun : g.Sunny K) (area : 0 < g.area Ω) (pos : 0 ≤ δ)
    (spoil : g.spoil Ω δ) (hap : 0 < a) (hy : K*a ≤ y)
    (xBook yBook : Booklet h A.b Z)
    (sat : ∀ G : Filament I, G.Red (s.onSlots T) → G.x = J →
      (A.fee yBook G).Satellite g y)
    (ready : ∀ x : ℚ, 0 < x → ∀ F G m, Duet s S T F G m →
      F.x = x • H → G.x = J →
      (A.stitch F G).Iso ∧
      GateReady g a x (A.fee xBook F) (A.fee yBook G) (A.joint z F G)) :
    Beaming s S T H J (A.meter g z a) Ω (fun x => g.gross x) (g.mass Ω a) δ := by
  intro n Y hY
  let G : Filament I := ⟨Y,n,J⟩
  obtain ⟨p,b⟩ := Visibility.gate k.instruments.ready sun Ω area δ pos spoil a y hap hy
    _ (sat G hY rfl)
  refine ⟨A.beam p, sized k p b.powered, ?_⟩
  intro m km e x hx X hX
  let F : Filament I := ⟨X,Slots.markers m S,x • H⟩
  obtain ⟨i,r⟩ := ready x hx F G m
    ⟨hX,hY,rfl,e,km.mono (fun _ => And.left),km.mono (fun _ => And.right)⟩ rfl rfl
  exact shines z k i p b r

end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
