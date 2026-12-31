module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air

/-!
# The joint exchange model also lies above the individual exchange blowups

So e.g., the measurement range in pressure with a joint Bonfire header
is already passing through those blowups.
This is an auxiliary check for the dictionary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Crewed

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A}

namespace Hot

variable (z : r.Hot)

open Classical in
def singly : S.Rattle := ⟨fun i => if i = z.i then r.tip i else .refl _⟩

lemma singly_solo : z.singly.Solo z.i z.a := by
  classical
  refine ⟨by simpa only [singly,ite_eq_left] using z.h, fun i hi => ?_⟩
  simp only [singly,ite_eq_right hi]; rfl

def singlyHot : z.singly.Hot := ⟨_,_,z.singly_solo.1⟩

def singlySpark (o : r.Spark A) : z.singly.Spark A := ⟨o.order⟩

lemma singly_valid (v : o.Valid) : (z.singlySpark o).Valid := by
  have embed {i a} (h : (z.singly.tip i).info = some a) :
      (r.tip i).info = some a := by
    by_cases e : i = z.i
    · subst i; simpa [singly] using h
    · rw [z.singly_solo.2 i e] at h
      contradiction
  exact ⟨fun _ _ h => v.pos _ _ (embed h), fun _ _ h => v.dvd_left _ _ (embed h),
    fun _ _ h => v.dvd_right _ _ (embed h), fun _ _ h => v.ne _ _ (embed h),
    fun _ _ h => v.lt_left _ _ (embed h), fun _ _ h => v.lt_right _ _ (embed h)⟩

lemma singly_hub : z.singlyHot.hub (z.singlySpark o) = z.hub o := rfl

end Hot

namespace Bonfire

variable (b : r.Bonfire o) (z : r.Hot)

include b in
lemma singly_exists [BonfireAPI R] (body : A.Body) :
    Nonempty (z.singly.Bonfire (z.singlySpark o)) :=
  BonfireAPI.exists_bonfire _ _ body _ (z.singly_valid b.sound.valid)

lemma dominates_hub [AirAPI S]
    (X : Model (Layer.plain S 1) A.T) (h : X.Valid)
    (hb : IsBlowup (z.hub o) X.map) :
    ∃ a : b.M.Map X, a.layer = .refl _ ∧ b.M.act.Equivariant X.act a.map := by
  have v := b.sound.polarized.toValid
  have g := hb.universal b.M.map (.inl v.charted)
    (by rw [← b.sound.ideal]; exact (b.coal z).u.stamp.principal)
    (v.dense.mono (z.hub_good o _))
  obtain ⟨a,ha⟩ := g.exists
  obtain ⟨e,p,rfl,l⟩ := AirAPI.map v h (f := .refl _) rfl ha
  exact ⟨p,l,e⟩

lemma dominates [AirAPI S] (c : z.singly.Bonfire (z.singlySpark o)) :
    ∃ a : b.M.Map c.M, a.layer = .refl _ ∧ b.M.act.Equivariant c.M.act a.map :=
  b.dominates_hub z c.M c.sound.polarized.toValid (by
    rw [← z.singly_hub]
    exact (c.sound.solo z.singlyHot z.singly_solo).1)

lemma singly_on [AirAPI S] (c : z.singly.Bonfire (z.singlySpark o))
    {O : Layer S} {X : A.Cell O} (hx : b.f.On X) (hi : c.min ≤ O.level) : c.f.On X := by
  obtain ⟨a,l,e⟩ := b.dominates z c
  obtain ⟨_,g,u,h⟩ := hx
  refine ⟨hi,g.trans a, ?_, h.trans e⟩
  change g.layer.e * a.layer.e = 1
  rw [u,one_mul,l]
  rfl

end Bonfire
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
