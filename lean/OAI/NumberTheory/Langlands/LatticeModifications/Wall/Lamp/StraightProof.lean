module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Walkway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.LitProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StraightSquare

/-!
# Permits out of the chamber over a palette map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ τ : Type} {E : A.Edition σ} {F : A.Edition τ}
  {a b : ℕ} {q r : Eon} {h : q.Valid S a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]
  {N N' : Node R.k}

variable (P : Street E (h.reed i α) N) (Q : Street F (h'.reed i β) N')
  (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (rel : A.D.Dye α → A.D.Dye β → Prop)
  (w : N'.Map N)
  (u : (h'.reed i β).Map (h.reed i α))


variable [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [Finite σ]

omit [Finite α] in
lemma build_walkway
    (body : A.Body) (v : E.Valid)
    (ok : ∀ x, E.ok (P.val x)) (ok' : ∀ y, F.ok (Q.val y))
    (into : E.Into F g)
    (reads : ∀ ⦃x y⦄, h.Clear x → h'.Clear y → rel x y →
      u.Reads (h'.light i y) (h.light i x))
    (sq : ∀ x y (f : (P.val x).Arrow (Q.val y)), f.Tracks u →
      Together (f.transplant.map.trans (P.win x).map) ((Q.win y).map.trans w.map)) :
    Walkway P Q g rel w u := by
  refine ⟨reads,⟨?_,?_⟩⟩
  · intro x
    filter_upwards [Q.builds body (h'.reed_valid i β) u (P.val x)] with _ ⟨f,t⟩
    exact ⟨_,f,t,rfl⟩
  rintro x y _ ⟨f,t,rfl⟩
  refine ⟨rfl, into.token_good body v (ok x) (ok' y) f, into.token_lit f,
    into.token_square body v (ok x) (ok' y) f (sq _ _ _ t), ?_⟩
  exact And.imp_right (fun h _ => h) (Street.post_hears body P Q reads t g)

variable {g u}

lemma home_walkway [Subsingleton R.I] [GlowAPI R]
    {d : Dial S σ} {e : Dial S τ}
    (body : A.Body) (v : d.Valid)
    (into : (A.chamber d).Into (A.chamber e) g)
    {j : R.JAll} {c : β → Option α}
    (hu : h.Echoes h' i j c u) (sub) :
    Walkway (homeStreet A d h i α) (homeStreet A e h' i β)
      g (fun x y => y.Reads j (R.pitch (j i)) c x (R.keystone q.t))
      (capMap u sub) u :=
  build_walkway _ _ _ _ _ _ body (chamber_valid body v)
    (fun _ => trivial) (fun _ => trivial) into (fun _ _ => GlowAPI.echo hu)
    (fun _ _ _ t => t.glint)

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
