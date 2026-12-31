module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Shelter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reflect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # The palace city -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open Mint AG Space Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}

structure Room (X : A.Rig) where
  Y : A.Rig
  g : X.farm.Transplant Y.farm
  m : g ∈ A.bunker.moves X Y

namespace Palace

variable {X : A.Rig} (E : A.Edition σ) (z : X.farm.special.gd.Pixel)

def tower : Node.Tower R.k Unit where
  obj _ := X.register z
  step _ := .refl _
  strict _ := Node.Map.strict_refl

@[implicit_reducible]
def city : City S σ (tower z) where
  cells _ := Room X
  q j := E.qr j.Y
  win j := ⟨_,j.g.map⟩
  moves i j := A.bunker.moves i.Y j.Y

variable {E z}

def floor (i : (city E z).Site) : A.Rig := i.2.Y

lemma moves {i j : (city E z).Site} {f} :
    f ∈ (city E z).battalion.moves i j ↔
      ∃ r : (floor i).Arrow (floor j), r.transplant = f :=
  Iff.rfl

variable (E z) in
@[implicit_reducible]
def base (a : A.Armed) : (city E z).Site :=
  ⟨(),X,.id _,a.policy.id _⟩

@[implicit_reducible]
def reach (a : A.Armed) {Y : A.Rig} (i : (city E z).Site)
    {f} (m : f ∈ A.bunker.moves (floor i) Y) :
    (city E z).Site :=
  ⟨(),Y,_,a.policy.comp m i.2.m⟩

lemma ok (v : E.Valid) (o : E.ok X.cell) (i : (city E z).Site) : E.ok (floor i).cell :=
  let ⟨r,_⟩ := i.2.m
  v.up o r.cell

lemma flourishes [Finite σ] (a : A.Armed) (b : A.Body)
    (v : E.Valid) (o : E.ok X.cell) : (city E z).Flourishes where
  rich := {
    sees i := (a.policy.day (floor i)).sees
    nice := by
      intro i j f m
      obtain ⟨r,rfl⟩ := moves.mp m
      exact ⟨b.ok r.cell,fun w => (v.pull r.cell (ok v o i) w).symm⟩
    id i := a.policy.id (floor i)
    comp g f := a.policy.comp g f
    healthy i := v.healthy b (ok v o i)
    floor i :=
      let d := a.policy.day (floor i)
      ⟨d.chart,d.airy,d.tiled,d.flat⟩
    tiny := by
      intro i J hj
      obtain ⟨_,f,m,t⟩ := a.policy.tiny (floor i) J hj
      exact ⟨reach a i m,f,m,t⟩
    meets := by
      intro i _ _ d e
      obtain ⟨_,f,m,t⟩ := a.policy.split (floor i) d e
      exact ⟨reach a i m,f,m,t⟩
  }
  ore := by
    intro i j k _ _ f g
    obtain ⟨_,⟨r,m⟩,⟨s,n⟩⟩ := a.policy.upper (floor j) (floor k)
    exact ⟨reach a j m,r,m,s,n,a.policy.uniq (a.policy.comp m f) (a.policy.comp n g)⟩

  square {x y i j} f := by
    refine ⟨(show x = y from rfl).le, ?_⟩
    have e := a.policy.uniq (a.policy.comp f.mem i.m) j.m
    change Nonempty (GD.Transform (Farm.Transplant.comp f.ref i.g).map j.g.map)
    erw [e]
    exact ⟨.ofEq rfl rfl⟩
  advance _ i _ := ⟨_,le_rfl,i,⟨_,a.policy.id _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Palace

end

/-! # Shelter in the palace -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Palace
open Mint AG Space GD City _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}
    [TempleAPI R.k]

private lemma shelter {I : Type} [Preorder I] {T : Node.Tower R.k I} {C : City S σ T}
    {i j : C.Site} (f : C.Road i j) {L : ELine i.Q.gd} (p : EPicR.cls L ∈ i.Q.gd.positive)
    {s : Set j.Q.Pixel} (fin : s.Finite)
    (h : ∀ z ∈ s, (z.map.trans f.ref.map).Temple)
    (c : ∀ x ∈ j.view.cap, ∃ z ∈ s, x ∈ z.set) :
    Shelter f L j.view.cap := by
  let y : j.Q.Pixel := ⟨_,j.view.closed,j.view.stable⟩
  let r (z : j.Q.Pixel) := (z ⊓ y).set
  have e : j.view.cap = ⋃ z ∈ s, r z := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    exact ⟨fun m => let ⟨z,t,v⟩ := c x m; ⟨z,t,v,m⟩,fun ⟨_,_,_,m⟩ => m⟩
  rw [e]
  clear e c
  induction s,fin using Set.Finite.induction_on with
  | empty => simpa using Shelter.empty
  | @insert z s _ _ ih =>
    rw [Set.biUnion_insert]
    refine .union (.nook ?_) (ih fun w m => h w (Set.mem_insert_of_mem _ m))
    have t : ((z ⊓ y).map.trans f.ref.map).Temple :=
      (h _ (Set.mem_insert ..)).pre
        (z.liftMap (z ⊓ y).reduced (z ⊓ y).map (fun x => ((z ⊓ y).mem x).1))
    exact t.positive p

variable {E : A.Edition σ} {X : A.Rig} {z : X.farm.special.gd.Pixel} {slot : R.I}

omit [TempleAPI R.k] in
lemma heath (h : z.set ⊆ X.heath slot)
    (i : (city E z).Site) :
    i.view.cap ⊆ (floor i).heath slot := by
  change ptMap i.2.g.sp ⁻¹' z.set ⊆ _
  obtain ⟨r,e⟩ := i.2.m
  erw [← e]
  exact (Set.preimage_mono h).trans (r.heath slot)

lemma sheltered [Finite σ] [S.Weather]
    (a : A.Armed) (b : A.Body) (p : A.D.Portrait)
    (v : E.Valid) (o : E.ok X.cell)
    (h : z.set ⊆ X.heath slot) : (city E z).Sheltered := by
  intro i
  obtain ⟨L,pos,m⟩ := v.beacon b (ok v o i)
  obtain ⟨_,r,s,fin,t,c⟩ := Shape.Weather.clouds a b p (floor i) slot
  let j := reach a i r.move
  let f : (city E z).Road i j := ⟨_,r.move⟩
  exact ⟨L,m,j,f,shelter f pos fin t (fun x hx => c _ (heath h j hx))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Palace

end

/-! # Pricing after activations -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Palace
open Mint AG Space Filter _root_.CategoryTheory Counter Battalion

universe u

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    (a : A.Armed) (b : A.Body)
    {σ : Type} [Finite σ] {E : A.Edition σ} {X : A.Rig} {z : X.farm.special.gd.Pixel}

private lemma eventual [(city E z).Flourishes] (v : E.Valid) (o : E.ok X.cell)
    {P : ∀ Y : A.Rig, (E.qr X).desk.Hom (E.qr Y).desk → Prop}
    (h : Later (base E z a) (fun j f => P (floor j) f.hom)) :
    ∀ᶠ Y : A.Rig in atTop, ∀ r : X.Arrow Y, P Y (r.transfer b v o) := by
  obtain ⟨j,g,m⟩ := h (.id _)
  filter_upwards [eventually_ge_atTop (floor j)] with Y hj r
  obtain ⟨t⟩ := hj
  let k := reach a j t.move
  let f : (city E z).Road j k := ⟨_,t.move⟩
  let u : (city E z).Road (base E z a) k := ⟨_,r.move⟩
  have e : f.comp (g.comp (.id _)) = u := Move.ext (a.policy.uniq (f.comp g).mem u.mem)
  have w := m f
  rw [e] at w
  exact w

include a in
theorem scepter [GD.TempleAPI R.k] [S.Weather] (p : A.D.Portrait)
    (mint : ∀ {σ : Type} [Finite σ] {T : Node.Tower R.k Unit}
      (C : City.{1} S σ T) [C.Flourishes], C.Sheltered → C.Detects) :
    Scepter.{u} A b := by
  intro σ _ E v X o i j z κ _ r x s c price h m l bal
  have : (city E z).Flourishes := flourishes a b v o
  have := mint _ (sheltered a b p v o h)
  let k := base E z a
  let g : k.view.Map (X.register z) := k.w.gaze
  have e : (EPicR.pull g.map).comp (E.qr X).H = k.Q.H :=
    LinearMap.ext fun _ => EPicR.pull_id _
  have t (u : Set k.Q.X.Pt) : ptMap g.f ⁻¹' u = u := by
    change ptMap (𝟙 _) ⁻¹' u = u; ext; simp
  have entry (n) : k.Entries (s n) j (g.kPull (x n)) := by
    intro _ _ dm
    have b := (m n dm).pull g
    erw [e,t] at b
    exact b
  have eq := bal.pull g
  erw [e,t] at eq
  exact eventual a b v o (P:=fun Y f =>
    (E.qr Y).desk.SumFormula (fun n => f.script (s n)) c (r.map f.depth) (f.poly price))
    (City.reflect entry l eq)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Palace

end
