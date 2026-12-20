/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Land
public import OAI.NumberTheory.RankCircuits.WFlags.Home
public import OAI.NumberTheory.RankCircuits.Lens.Stability

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square HX HX.Obj
open Pas Igneous Igneous.Freeze
set_option synthInstance.maxSize 4096


namespace Pas
variable {z : Archive} {s : Slot}

/-- Natural cabin motion on this slot. -/
def Neat (f : (z.main.X s).Aut) : Prop :=
  ∀ ⦃j : (z.main.X s).End⦄, CabinLink z j → Across j f f



lemma link_scalar {c : z.main.k.K} (hs : z.main.Live s) (hc : z.main.Cheap (z.main.scalar c)) :
    CabinLink z (z.main.ver s (z.main.scalar c)) :=
  ⟨hs,hs,fun h => (z.main.br_scalar_comm hs hc h).symm⟩

namespace Neat
variable {f f' : (z.main.X s).Aut}

lemma one : Neat (1 : (z.main.X s).Aut) := fun _ _ => Across.one _
lemma inv (h : Neat f) : Neat f⁻¹ := fun _ hj => (h hj).inv
lemma mul (h : Neat f) (k : Neat f') : Neat (f*f') := fun _ hj => (h hj).mul (k hj)

lemma stable (hf : Neat f) {g : Scale} (hs : z.main.Live s) (hg : g ≤ z.main.d)
    {U} (h : z.main.Stable s g U) :
    z.main.Stable s g (f.hom.image U) :=
  h.image (fun x => hf (link_rad _ hs x)) (fun _ hc => hf (link_scalar hs (by trop)))


variable (T : Torch z) (s : Slot) {m : ℕˢ} (x : HP z.Spect (HFin m))

lemma cold (u) : Neat (T.cold s u) := fun _ h => h.cold T u
lemma gun (k) : Neat (T.gun s k) := cold ..
lemma mast (k) : Neat (T.mast s k) := cold ..
lemma yaw (k) : Neat (T.yaw s k) := cold ..
lemma shift (k) : Neat ((z.helm s).shift x k) := fun _ h => h.shift ..
lemma roll (k) : Neat (T.roll s x k) := fun _ h => h.roll ..
lemma swing (w) : Neat (T.swing s x w) := roll ..

end Neat
end Pas


variable {z : Archive} {s : Slot} {p : HPrime} {m : Mode}

namespace Igneous.Freeze.Landing
variable (d : Landing z s p m) (T : Torch z)


local notation "X" => z.main.X s
local notation "Y" => z.main.Y s p m
local notation "A" => z.main.home s m

/-- Specialize at a landing. -/
def Taxi (_d : Landing z s p m) (f : (X).Aut) (g : (Y).Aut) : Prop :=
  (A).Spec (A) p f.hom g.hom

variable {d}
variable {f f' : (z.main.X s).Aut} {g g' : (z.main.Y s p m).Aut}

lemma Taxi.spec (h : d.Taxi f g) : (A).Spec (A) p f.hom g.hom := h

lemma Taxi.mul (h : d.Taxi f g) (k : d.Taxi f' g') :
    d.Taxi (f*f') (g*g') :=
  h.spec.comp k.spec

lemma Taxi.inv (h : d.Taxi f g) : d.Taxi f⁻¹ g⁻¹ :=
  h.spec.inv f.bijective g.bijective

lemma Taxi.dy (h : d.Taxi f g) (F : (X).Flag) :
    z.main.dyHome s p m (f • F) = g • z.main.dyHome s p m F :=
  h.spec.dy_move _

variable (d)

lemma taxi_cold {u} (hu : Safe u) :
    d.Taxi (T.cold s u) (d.deck.wind T u) := by
  unfold Taxi
  rw [T.cold_hom d.slot hu,d.deck.wind_hom T (hu.cooled d.test)]
  exact z.main.home_spec_br d.slot d.prime d.mode.valid d.mode.valid (hu.cheap T)
    (d.flies ((hu.cooled d.test).unitLocal T d.test).1)


lemma taxi_gun {k} (hk : LoadsRaw k) :
    d.Taxi (T.gun s k) (d.deck.gun T k) :=
  d.taxi_cold T (hk.safe_rock T)

lemma taxi_mast {k} (hk : LoadsRaw k) :
    d.Taxi (T.mast s k) (d.deck.mast T k) :=
  d.taxi_cold T (hk.safe_flag T)

lemma taxi_yaw (k) :
    d.Taxi (T.yaw s k) (d.deck.yaw T k) :=
  d.taxi_cold T (T.pivot_safe k)


lemma spec_seat {P} (h : LoadsMat P) :
    (A).Spec (A) p ((z.helm s).seat P) (d.deck.helm.seat P) :=
  z.main.home_spec_ver d.slot d.prime d.mode.valid d.mode.valid
    (z.hawser.cheap (Hawser.fits_of_loads (by trop) (by trop) h))
    (d.flies (z.hitch_ok p P))


variable {n : ℕˢ} {x : HP z.Spect (HFin n)}

lemma taxi_shift (hn : Vol n) {k} (hk : LoadsRaw k) (hx : hpFree x k) :
    d.Taxi ((z.helm s).shift x k) (d.deck.helm.shift x k) := by
  unfold Taxi
  rw [(z.cold_fueled d.slot).shift_seat_of_free hn hk hx,
    d.deck.fueled.shift_seat_of_free hn hk hx]
  exact d.spec_seat (hn.shift x hk)


lemma taxi_roll {k} (hk : Ready x k) :
    d.Taxi (T.roll s x k) (d.deck.roll T x k) :=
  let a := d.taxi_gun T hk.node_raw
  (d.taxi_gun T hk.loads.driven).mul
    ((a.inv.mul (d.taxi_shift hk.vol hk.loads.raw.neg hk.free.neg)).mul a)

lemma taxi_swing {w} (hw : Ready x (tickMany w)) :
    d.Taxi (T.swing s x w) (d.deck.swing T x w) :=
  d.taxi_roll T hw

lemma taxi_swing_const (hn : Vol n) {t : ℝˢ} (ht : t ≼ₐ[pasFuel] 1) :
    d.Taxi (T.swing s x (iconst _ t)) (d.deck.swing T x (iconst _ t)) :=
  d.taxi_swing T (.tick hn (.const ..) (fun _ => by simpa using ht))

end Igneous.Freeze.Landing

end OAI.NumberTheory.RankCircuits
