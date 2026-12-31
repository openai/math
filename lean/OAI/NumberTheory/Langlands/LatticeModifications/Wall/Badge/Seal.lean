module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

/-!
# Badges correspond to full tickets
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Shape

variable {R : Roster} {S : Shape R} {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]

namespace Badge

variable (b : Badge S A)

/-- Full chamber tickets. -/
def steel : S.plate ⊤ ⊤ A :=
  (fun i => (b.mark i).ticket, ((S.run S.fits_max).app b.data).2)

/-- The chain(s) reached with this marking, including auxiliaries. -/
def pole : S.poles A := (S.result ..).app b.steel

lemma front_steel : (S.front ..).app b.steel = (S.run S.fits_max).app b.data :=
  Prod.ext (funext fun i => (b.mark i).atlas_ticket) rfl

lemma map_steel (φ : A ⟶ B) :
    (b.map φ).steel = (S.plate ..).map φ b.steel :=
  Prod.ext (funext fun i => ((b.mark i).map_ticket φ).symm)
    (congrArg (fun z : S.uTrim ⊤ B => z.2) ((S.run S.fits_max).naturality φ b.data))

lemma map_pole (φ : A ⟶ B) :
    (b.map φ).pole = S.poles.map φ b.pole := by
  rw [pole,map_steel,Hom.naturality]; rfl

lemma exists_steel (x : S.atlas ⊤ A) (d : S.plate ⊤ ⊤ A)
    (hd : (S.front ..).app d = (S.run S.fits_max).app x) :
    ∃ b : Badge S A, b.data = x ∧ b.steel = d := by
  choose g h e using fun i => S.exists_ticket x i (d.1 i)
    (congrArg (fun z : S.uTrim ⊤ A => z.1 i) hd)
  exact ⟨⟨x,g,h⟩,rfl,Prod.ext (funext e)
    (congrArg (fun z : S.uTrim ⊤ A => z.2) hd.symm)⟩

lemma steel_ext {b b' : Badge S A} (hd : b.data = b'.data) (he : b.steel = b'.steel) :
    b = b' :=
  Badge.ext hd (funext fun i => S.g_of_ticket_eq (h := b.mark i) (h' := b'.mark i)
    (congrArg (fun z : S.plate ⊤ ⊤ A => z.1 i) he))

variable {t t' m m' l l' : ℕ∞}

def slip (t m : ℕ∞) : S.plate t m A :=
  (S.lowerPlate le_top le_top).app b.steel

lemma slip_top : b.slip ⊤ ⊤ = b.steel := by simp [slip]

lemma result_slip : (S.result t m).app (b.slip t m) = b.pole := rfl

lemma map_slip (φ : A ⟶ B) :
    (b.map φ).slip t m = (S.plate ..).map φ (b.slip t m) := by
  rw [slip,map_steel,Hom.naturality]; rfl

lemma lower_slip (ht : t ≤ t') (hm : m ≤ m') :
    (S.lowerPlate ht hm).app (b.slip t' m') = b.slip t m := by
  simp [slip,← Space.comp_app]

variable {Y Y' : Space R.k} {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles}
    {h : S.Fits m l} {h' : S.Fits m' l'}

/-- Truncated data of the badge. -/
structure Seals (d : S.lease t h f A) : Prop where
  low : b.low l = d.1.2
  slip : b.slip t m = d.1.1.1.1

lemma Seals.pole {b : Badge S A} {d : S.lease t h f A} (hd : b.Seals d) :
    b.pole = f.app ((S.target ..).app d) :=
  (congrArg (Hom.app (S.result t m)) hd.slip).trans d.1.1.2

lemma Seals.map {b : Badge S A} {d : S.lease t h f A} (hd : b.Seals d)
    (φ : A ⟶ B) :
    (b.map φ).Seals ((S.lease ..).map φ d) :=
  ⟨by rw [low_map,hd.low];rfl,by rw [map_slip,hd.slip];rfl⟩

lemma Seals.ext {b : Badge S A} {d d' : S.lease t h f A} (hd : b.Seals d) (hd' : b.Seals d')
    (e : (S.target ..).app d = (S.target ..).app d') : d = d' :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (hd.slip.symm.trans hd'.slip) e))
    (hd.low.symm.trans hd'.low))

lemma exists_seal_top (d : S.lease ⊤ S.fits_max f A) : ∃ b : Badge S A, b.Seals d := by
  obtain ⟨b,hb,e⟩ := exists_steel d.1.2 d.1.1.1.1 d.2
  exact ⟨b,(forget_refl b.data).trans hb,b.slip_top.trans e⟩

variable [RoadAPI S]

lemma Seals.lower {b : Badge S A} {d : S.lease t' h' f' A} (hd : b.Seals d)
    (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l') (g : Y' ⟶ Y) (e : g ≫ f = f') :
    b.Seals ((S.leaseMap h h' ht hm hl g e).app d) :=
  ⟨by rw [← forget_low b hl,hd.low];rfl, by rw [← lower_slip b ht hm,hd.slip];rfl⟩

lemma front_slip (h : S.Fits m l) :
    (S.front t m).app (b.slip t m) = (S.run h).app (b.low l) := by
  rw [slip, ← Space.comp_app, lowerPlate_front, Space.comp_app,
    front_steel, ← Space.comp_app, S.cross_run h S.fits_max le_top le_top]; rfl

def stamper (t : ℕ∞) (h : S.Fits m l) (y : Y A) (e : b.pole = f.app y) :
    S.lease t h f A :=
  ⟨(⟨(b.slip t m,y),e⟩,b.low l), b.front_slip h⟩

lemma seals_stamper (y : Y A) (e : b.pole = f.app y) : b.Seals (b.stamper t h y e) :=
  ⟨rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
