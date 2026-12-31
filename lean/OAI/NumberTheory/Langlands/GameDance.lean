module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves.GameAlbum
public import OAI.NumberTheory.Langlands.CohomDance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageDeck

/-!
# Actions on game powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission

open CategoryTheory FundamentalCurve Context

variable {Z : Type} [TopologicalSpace Z]

/-- Least permissions. -/
abbrev hush (Z : Type) [TopologicalSpace Z] (n : ℕ) (h : 0 < n) : Permission Z :=
  ⟨n, h, fun _ => ∅, fun _ => isOpen_empty⟩

/-- Full permissions. -/
abbrev loud (Z : Type) [TopologicalSpace Z] (n : ℕ) (h : 0 < n) : Permission Z :=
  ⟨n, h, fun _ => Set.univ, fun _ => isOpen_univ⟩

variable [Group Z] {P Q : Permission Z} {n : ℕ} {h : 0 < n}

lemma respect_hush (f) : P.Respect (hush Z n h) f :=
  (respect_iff f).mpr (fun _ _ hz => hz.elim)

lemma respect_loud {f} (hf : Function.Injective (fun i => (f.label i).leg)) :
    (loud Z n h).Respect Q f := by
  refine (respect_iff f).mpr (fun p z _ => ?_)
  rcases lt_or_gt_of_ne (hf.ne p.lt.ne) with e|e
  · exact (allowed_lt (y := z • f.label p.j) e).mpr (Set.mem_univ _)
  · exact (allowed_gt (y := z • f.label p.j) e).mpr (Set.mem_univ _)

variable {Γ : Type} [Group Γ]

/-- Underlying context action. -/
def untag (φ : Γ →* End P) : Γ →* End P.ctx where
  toFun g := (φ g : P ⟶ P).sub
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

/-- An action preserving permissions gives action on permission object. -/
def tagged (φ : Γ →* End P.ctx) (e : ∀ g, P.Respect P (φ g)) :
    Γ →* End P where
  toFun g := (⟨φ g,e g⟩ : P ⟶ P)
  map_one' := hom_ext (map_one φ)
  map_mul' g h := hom_ext (map_mul φ g h)

/-- All actions allowed with least permissions. -/
def hushAction (h : 0 < n) (φ : Γ →* End (free Z n)) :
    Γ →* End (hush Z n h) := tagged φ (fun _ => respect_hush _)

omit [TopologicalSpace Z] in
lemma leg_inverse {c : Context Z} (φ : Γ →* End c) (g i) :
    ((φ g⁻¹ : c ⟶ c).label ((φ g : c ⟶ c).label i).leg).leg = i := by
  change ((φ g * φ g⁻¹ : End c) |>.label i).leg = i
  rw [← map_mul,mul_inv_cancel,map_one]; rfl

/-- All actions allowed with full permissions. -/
def loudAction (h : 0 < n) (φ : Γ →* End (free Z n)) :
    Γ →* End (loud Z n h) :=
  tagged φ (fun g => respect_loud (Function.LeftInverse.injective
    (g := fun j => ((φ g⁻¹ : _ ⟶ _).label j).leg)
    (leg_inverse φ g)))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)


variable {Γ Δ : Type} [Group Γ] [Group Δ]
  {P Q : Permission G.Z}

/-- Presentation of the quotient. -/
def dance (φ : Γ →* End P) : l.album.Dance P Γ where
  φ := φ
  deck := (g.curve true).deck true (Permission.untag φ)
  move _ := rfl

/-- Every equivariant substitution is a step, by the standard induced map
on the action quotients. -/
def step (φ : Γ →* End P) (ψ : Δ →* End Q) (i : Γ →* Δ) (f : P ⟶ Q)
    (e : ∀ a : Γ,
      (φ a : P ⟶ P).sub ≫ f.sub = f.sub ≫ (ψ (i a) : Q ⟶ Q).sub) :
    (l.dance φ).Step (l.dance ψ) where
  f := f
  i := i
  eqv a := Permission.hom_ext (e a)
  F := (g.curve true).deckSub true (Permission.untag φ) (Permission.untag ψ) i f.sub e
  tag _ := rfl
  lift _ := ⟨𝟙 _,baseMap_id _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves
