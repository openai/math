/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Lens.Split
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable (z : Station) {X : z.C.Obj}

/-- Stability under vertical scalar multiplication at moderate price. -/
def ScalarStableFor (v : z.mat → X ⟶ₕ X) (g : Scale) (U : X.Sub) :=
  ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) → (v (z.scalar c)).image U ⊆ₐ[g] U

/-- Stable: split radially and stable under vertical scalars. -/
structure StableFor (P : RadialView X) (v : z.mat → X ⟶ₕ X)
    (g : Scale) (U : X.Sub) : Prop where
  split : P.Split g U
  scalar : ScalarStableFor z v g U

section

/-- Stability under vertical scalar multiplication at moderate price. -/
abbrev Station.ScalarStable (s : Slot) := ScalarStableFor z (z.ver s)

/-- Stable: split radially and stable under vertical scalars. -/
abbrev Station.Stable (s : Slot) := StableFor z (z.rad s) (z.ver s)
end

variable {z} {Y : z.C.Obj}
variable {v : z.mat → X ⟶ₕ X} {w : z.mat → Y ⟶ₕ Y} {g h : Scale}
variable {U V : X.Sub} {T : Y.Sub}

namespace ScalarStableFor

theorem dot (s : ScalarStableFor z v g U)
    {c : z.k.K} (hc : g.Mod (z.price (z.scalar c)))
    {x : X.El (g.eye z.G)} (hx : x ∈ₕ U) : v (z.scalar c) x ∈ₕ U :=
  s c hc ((v _).mem_image_of_mem hx)


theorem mk (s : ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) →
    ∀ x : X.El (g.eye z.G), x ∈ₕ U → v (z.scalar c) x ∈ₕ U) :
    ScalarStableFor z v g U := by
  intro c hc x hx
  obtain ⟨_, hu, rfl⟩ := Hom.mem_image.mp hx
  exact s c hc _ hu

theorem bot : ScalarStableFor z v g ⊥ := by
  intro c hc; rw [Hom.image_bot]

theorem top : ScalarStableFor z v g ⊤ :=
  fun _ _ => .of_le le_top

theorem weaken (s : ScalarStableFor z v g U) (e : h ≤ g) :
    ScalarStableFor z v h U :=
  fun c _ => (s c (by trop)).weaken_eye e

theorem congr (s : ScalarStableFor z v g U) (e : U ≡ₐ[g] V) :
    ScalarStableFor z v g V :=
  mk fun _ hc _ hx => e.1 (s.dot hc (e.2 hx))

theorem inf (s : ScalarStableFor z v g U) (t : ScalarStableFor z v g V) :
    ScalarStableFor z v g (U ⊓ V) := by
  refine mk ?_
  intro c hc x; rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]
  exact fun hx => ⟨s.dot hc hx.1,t.dot hc hx.2⟩

theorem sup (s : ScalarStableFor z v g U) (t : ScalarStableFor z v g V) :
    ScalarStableFor z v g (U ⊔ V) := by
  refine mk ?_
  intro c hc x; rw [Obj.Sub.mem_sup,Obj.Sub.mem_sup]
  rintro ⟨_, hx, _, hy, rfl⟩
  exact ⟨_, s.dot hc hx, _, t.dot hc hy, (Hom.apply_add ..).symm⟩

theorem image (s : ScalarStableFor z v g U) {f : X ⟶ₕ Y}
    (comm : ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) →
      (w (z.scalar c)).comp f = f.comp (v (z.scalar c))) :
    ScalarStableFor z w g (f.image U) := by
  refine mk ?_
  intro c hc x; rw [Hom.mem_image,Hom.mem_image]
  rintro ⟨u, hu, rfl⟩
  exact ⟨_, s.dot hc hu, by simpa using Hom.congr (comm c hc).symm u⟩

theorem preimage (s : ScalarStableFor z w g T) {f : X ⟶ₕ Y}
    (comm : ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) →
      (w (z.scalar c)).comp f = f.comp (v (z.scalar c))) :
    ScalarStableFor z v g (f.preimage T) := by
  refine mk ?_
  intro c hc x
  rw [Hom.mem_preimage,Hom.mem_preimage,← Hom.comp_apply,← comm c hc,Hom.comp_apply]
  exact s.dot hc

theorem prod (s : ScalarStableFor z v g U) (t : ScalarStableFor z w g T) :
    ScalarStableFor z (fun A => (v A).prod (w A)) g (U.prod T) := by
  refine mk ?_
  intro c hc x; simp
  exact fun hx hy => ⟨s.dot hc hx,t.dot hc hy⟩

end ScalarStableFor

namespace StableFor
variable {P : RadialView X} {Q : RadialView Y}

theorem bot : StableFor z P v g ⊥ := ⟨.bot,.bot⟩
theorem top : StableFor z P v g ⊤ := ⟨.top,.top⟩

theorem weaken (s : StableFor z P v g U) (e : h ≤ g) : StableFor z P v h U :=
  ⟨s.split.weaken e,s.scalar.weaken e⟩

theorem congr (s : StableFor z P v g U) (e : U ≡ₐ[g] V) : StableFor z P v g V :=
  ⟨s.split.congr e,s.scalar.congr e⟩

theorem inf (s : StableFor z P v g U) (t : StableFor z P v g V) :
    StableFor z P v g (U ⊓ V) :=
  ⟨s.split.inf t.split,s.scalar.inf t.scalar⟩

theorem sup (s : StableFor z P v g U) (t : StableFor z P v g V) :
    StableFor z P v g (U ⊔ V) :=
  ⟨s.split.sup t.split,s.scalar.sup t.scalar⟩

theorem prod (s : StableFor z P v g U) (t : StableFor z Q w g T) :
    StableFor z (P.prod Q) (fun A => (v A).prod (w A)) g (U.prod T) :=
  ⟨s.split.prod t.split,s.scalar.prod t.scalar⟩

theorem image (s : StableFor z P v g U) {f : X ⟶ₕ Y}
    (radial : ∀ x, (Q x).comp f = f.comp (P x))
    (comm : ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) →
      (w (z.scalar c)).comp f = f.comp (v (z.scalar c))) :
    StableFor z Q w g (f.image U) :=
  ⟨s.split.image radial,s.scalar.image comm⟩

theorem preimage (s : StableFor z Q w g T) {f : X ⟶ₕ Y}
    (radial : ∀ x, (Q x).comp f = f.comp (P x))
    (comm : ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) →
      (w (z.scalar c)).comp f = f.comp (v (z.scalar c))) :
    StableFor z P v g (f.preimage T) :=
  ⟨s.split.preimage radial,s.scalar.preimage comm⟩

end StableFor
end OAI.NumberTheory.RankCircuits.Square
