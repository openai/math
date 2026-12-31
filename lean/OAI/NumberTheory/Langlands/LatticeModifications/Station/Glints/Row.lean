module

public import OAI.NumberTheory.Langlands.LatticeModifications.MintGlint
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitGate

/-! # Badge glints to lifted film -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type*}
    {r : Station I l y} {A : Badges} {i : I}
    (k : l.Kinematics) (d : l.Detection) {v : PieSeason}
    (h : r.Glints A i v.ε)
    {x : r.poses A i} (hx : x.Inside r.x (r.micro i) A)
    {w : l.Window} (hw : w.1 = 1)

include k d h hx hw

lemma Glints.row (z : ℕ) (hz : z ∈ A.slots) (a : Bool) (t : S.clock.Color)
    (b : Badge) (hb : b ∈ A) (e : z = b.slot) (ea : a = r.s0.side b.col)
    (et : t = r.s0.color b.col)
    (m : Micro) (j : m.Worker) (u) (var : S.clock.Variant)
    (g : Option S.clock.Aux) (c : m.Recut) :
    (((x.pair ⟨z,hz⟩).window w).site a).plate.Shines v.s u v.ε t var g c.val
      (x.songs (r.s i) b (e ▸ hz) m j (var,g,c)) := by
  subst z a t
  rw [← h.side b hb]
  exact (h.move b hb _ (hx b hb)).shines k d (x.pair ⟨_,hz⟩) hw (h.ordered b hb)
    (h.color b hb) ..


lemma Glints.lit {ss ι} (z : ℕ) (hz : z ∈ A.slots) (G : Garland (y z) ss ι)
    {T : Take} {P Q} (sp : T.Splits A P Q) {m : Micro}
    (tag : T.Leaf m → ι)
    (slots : ∀ a : T.Leaf m, z = a.1.val.slot)
    (side : ∀ a, (G.side (tag a)).val = r.s0.side a.1.val.col)
    (color : ∀ a, G.color (tag a) = r.s0.color a.1.val.col)
    {C} (rig : Engine.Rig S.clock (T.stock r.x m) C) (u) :
    Garland.Lit (G := G)
      (fun b => (((x.pair ⟨z,hz⟩).window w).site (G.side b)).plate)
      v u tag rig (rig.hire.film (sp.tracks r i m x)) := by
  intro j
  let a := rig.hire.leaf j
  exact Glints.row k d h hx hw z hz _ _ _ (sp.sub a.1.prop)
    (slots a) (side a) (color a) m a.2 ..

end OAI.NumberTheory.Langlands.LatticeModifications.Station
