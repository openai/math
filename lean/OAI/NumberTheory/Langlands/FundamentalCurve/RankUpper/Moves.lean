module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Catalog
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryPencil
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Plane.Span
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Efface
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generating the rank-bound moves

For the effacement, we can work on the two-variable slice of a given
pencil module. Thus only one-dimensional section spanning is needed.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED ED.Division bip
open scoped Ac

variable [Division] {d : Type} [Fintype d]

namespace Site

def incl (s : Site d) (W : Width d) (x : d → GaussRat) :=
  lift (s.F.map (sqS W x)) (s.F.map (sqT W x))

theorem seq [PencilExtension.{0}] (s : Site d) (W : Width d) (x : d → GaussRat) :
    ∃ p : Mor _ (s.F (W + twice x + twice x)), ShortExactA (s.incl W x) p := by
  have h := (s.R.short_iff ..).mp
    (s.pencil.pencil_sq s.eff (W := W) trivial x trivial trivial)
  let X := W + twice x
  let p := s.R.j.map (desc (-s.A.map (sqT X x)) (s.A.map (sqS X x)))
  unfold incl F Diagram.post
  dsimp only
  refine ⟨(s.R.j.bipIso ..).inv ≫ₐ p, h.of_iso (.refl _) (s.R.j.bipIso ..) (.refl _) ?_ ?_⟩
  · simp [AF.bipIso_lift]
  · simp [p, X]

theorem comp (s : Site d) {W X Y} (f : Arrow W X) (g : Arrow X Y) :
    s.F.map (Division.comp f g) = s.F.map f ≫ₐ s.F.map g := by
  simp [F, Diagram.post, s.pencil.comp trivial trivial trivial]

theorem add (s : Site d) {W X} (f g : Arrow W X) :
    s.F.map (f + g) = s.F.map f + s.F.map g := by
  simp [F, Diagram.post, s.pencil.add trivial trivial]
  rfl

end Site

omit [Division] in
theorem divides_lift {C : Ac} {A X Y Z : C} {i : Mor A X} {p : Mor A (bip Y Z)}
    (h : ∃ f, i ≫ₐ f = p ≫ₐ fst) (k : ∃ g, i ≫ₐ g = p ≫ₐ snd) :
    ∃ e, i ≫ₐ e = p := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨lift f g, by apply bip.ext_in <;> simp [h,k]⟩

namespace Plane

variable [Laws] [UnaryPencil]

abbrev M := 0 + twice joint
abbrev P := 0 + twice left
abbrev T := P + twice right

theorem factor (s : Site Pair) (f : Arrow 0 T) :
    ∃ l, s.incl 0 joint ≫ₐ l = s.F.map f := by
  obtain ⟨a,b,rfl⟩ := span f
  refine ⟨desc (s.F.map a) (s.F.map b), ?_⟩
  rw [Site.incl, lift_desc, s.add, s.comp, s.comp]

theorem factor4 (s : Site Pair) :
    ∃ l, s.incl 0 joint ≫ₐ l =
      s.incl 0 left ≫ₐ bip.map (s.incl P right) (s.incl P right) := by
  apply divides_lift <;> apply divides_lift
  all_goals
    simp [Site.incl, ← Site.comp]
    exact factor s _

theorem reverse [PencilExtension.{0}] (s : Site Pair) :
    let X := s.F (T + twice right)
    let Y := s.F T
    Graded (bip (s.F (M + twice joint)) (bip (bip Y Y) (bip Y Y)))
      [X, X, s.F (P + twice left), s.F M, s.F M] := by
  obtain ⟨_,u⟩ := s.seq 0 joint
  obtain ⟨_,v⟩ := s.seq 0 left
  obtain ⟨_,w⟩ := s.seq P right
  exact graded_efface u v (short_map w w) (factor4 s) (.two ..) (.two ..)

end Plane

variable [PencilExtension.{0}]

def sliceSite (s : Site d) (W : Width d) (u v : d → GaussRat) : Site Plane.Pair :=
  let L := Plane.basis u v
  { C := s.C
    T := s.T
    A := (s.A.twist W).subst L
    eff := s.eff
    pencil := by
      have h : IsPencil s.T Set.univ (s.A.twist W) :=
        PencilExtension.twist s.eff s.pencil s.pencil.domain (fun _ _ => trivial)
      refine PencilExtension.subst s.eff h ?_ (fun _ _ => trivial)
      exact ⟨⟨0,trivial⟩, fun _ _ _ _ => trivial⟩
    R := s.R }

open Plane in
theorem reverse_move [Laws] [UnaryPencil] (W : Width d) (u v : d → GaussRat) :
    let V := W + twice (u+v)
    let p := (9:ℕ) • twice u
    let q := (9:ℕ) • twice v
    let Y := W + p + q
    catalog.Move [V + twice (u+v), Y, Y, Y, Y]
      [Y + q, Y + q, W + p + p, V, V] := by
  intro V p q Y
  apply catalog_move
  intro s
  let atW (x : Width Pair) := x.pull (basis u v) + W
  have step x y : atW (x+y) = atW x + y.pull (basis u v) := by
    simp only [atW, Width.add_pull]
    exact add_right_comm ..
  have zero : atW 0 = W := by simp [atW]
  have h := reverse (sliceSite s W u v)
  change (let X := s.F (atW (T + twice right))
          let Y' := s.F (atW T)
          Graded (bip (s.F (atW (M + twice joint))) (bip (bip Y' Y') (bip Y' Y')))
            [X, X, s.F (atW (P + twice left)), s.F (atW M), s.F (atW M)]) at h
  simp only [T,P,M,step,zero,pull_joint,pull_left,pull_right] at h
  refine h.iso (bip.iso (.refl _) ?_)
  exact (assoc ..).trans
    (bip.iso (.refl _) (bip.iso (.refl _) (bip.iso (.refl _) (rightZero _).symm)))

public theorem moves_catalog [Laws] [UnaryPencil] :
    Moves (ι := d) catalog where
  start := catalog_start
  forward W v := catalog_move (by
    intro s
    obtain ⟨_,u⟩ := s.seq W v
    exact (Graded.cons ⟨_,_,u⟩ (.one _)).iso (bip.iso (.refl _) (rightZero _).symm))
  reverse W u v := by
    refine ⟨9, ?_⟩
    have h := reverse_move W (bothRow u 0) (bothRow 0 v)
    have : bothRow u 0 + bothRow 0 v = bothRow u v := by
      funext i
      by_cases e : i.2 = 0 <;> simp [bothRow,e]
    rw [this] at h
    exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
