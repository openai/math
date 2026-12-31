module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Hall
import OAI.NumberTheory.Langlands.StringDiagramTactic
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact

/-!
# Annual welding with spectators

Yearly identifications for Hall cast, batteries, and sensors.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology


namespace Annual

open CategoryTheory.Langlands

open Gadget Palet

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X V Y R D E F : N}

def spin (R Y F : N) : Mor ((R ⊗ₒ Y) ⊗ₒ F) ((R ⊗ₒ F) ⊗ₒ Y) :=
  (tAssoc ..).hom ≫ₐ R ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv

theorem spin_spin (R Y F : N) : spin R Y F ≫ₐ spin R F Y = aid _ := by
  unfold spin
  strings

theorem spin_rect (A : G.c.Cut R) (B : G.c.Cut Y) (C : G.c.Cut F) :
    G.c.Moves (G.rect (G.rect A B) C) (spin ..) (G.rect (G.rect A C) B) :=
  (G.assoc ..).seq ((moves_rect (G.c.moves_aid _) (G.braid ..)).seq (G.assoc ..).inv)

variable (m : Mor (X ⊗ₒ V) R)

def feed (Y : N) : Mor (X ⊗ₒ (V ⊗ₒ Y)) (R ⊗ₒ Y) :=
  (tAssoc ..).inv ≫ₐ m ▷ₐ Y

def weld (A : G.c.Cut X) (P : G.c.Cut (V ⊗ₒ Y)) :=
  G.c.map (feed m Y) (G.rect A P)

variable (A : G.c.Cut X) (P : G.c.Cut (V ⊗ₒ Y))

theorem weld_rect (B : G.c.Cut V) (C : G.c.Cut Y) :
    weld G m A (G.rect B C) = G.rect (G.c.map m (G.rect A B)) C := by
  rw [weld,feed, Palet.map_seq,(G.assoc ..).inv.eq,map_rect,map_aid]

theorem spin_cast (F : N) :
    castAlong (feed m Y) F ≫ₐ spin .. = feed (castAlong m F) Y := by
  unfold castAlong feed spin plug
  strings

theorem cast_rect (B : G.c.Cut V) (C : G.c.Cut F) :
    G.c.map (castAlong m F) (G.rect (G.rect A C) B) =
      G.rect (G.c.map m (G.rect A B)) C := by
  have e : castAlong m F = spin X F V ≫ₐ m ▷ₐ F := by
    unfold castAlong spin plug
    strings
  rw [e,Palet.map_seq,(spin_rect ..).eq,map_rect,map_aid]

theorem weld_cast (C : G.c.Cut F) :
    weld G (castAlong m F) (G.rect A C) P =
      G.c.map (spin ..) (G.rect (weld G m A P) C) := by
  rw [weld, ←spin_cast, Palet.map_seq, cast_rect]; rfl

theorem weld_swim (F : N) (B : G.c.Cut (X ⊗ₒ F)) :
    G.c.map (tAssoc ..).hom (weld G (castAlong m F) B P) =
      G.c.map (swim m F Y) (G.rect B P) := by
  have e : feed (castAlong m F) Y ≫ₐ (tAssoc ..).hom = swim m F Y := by
    unfold feed castAlong swim plug
    strings
  rw [weld, ←Palet.map_seq,e]

theorem plug_le (f : Mor (X ⊗ₒ V) R) (p : Mor D (V ⊗ₒ E)) (B : G.c.Cut D)
    (Q : G.c.Cut V) (h : G.c.map p B ≤ G.rect Q ⊤) :
    G.c.map (plug p f) (G.rect A B) ≤ G.rect (G.c.map f (G.rect A Q)) ⊤ := by
  rw [plug,Palet.map_seq,map_rect,map_aid,Palet.map_seq]
  calc
    _ ≤ G.c.map (f ▷ₐ E) (G.c.map (tAssoc ..).inv (G.rect A (G.rect Q ⊤))) :=
      G.c.map_mono _ (G.c.map_mono _ (G.rect_mono le_rfl h))
    _ = _ := by rw [(G.assoc ..).inv.eq,map_rect,map_aid]

def ray (V : N) (p : Mor D (Y ⊗ₒ E)) := V ◁ₐ p ≫ₐ (tAssoc ..).inv

theorem weld_shot (p : Mor D (Y ⊗ₒ E)) (B : G.c.Cut (V ⊗ₒ D))
    (h : G.c.map (ray V p) B ≤ G.rect P ⊤) :
    G.c.map (ray R p) (weld G m A B) ≤ G.rect (weld G m A P) ⊤ := by
  have e : feed m D ≫ₐ ray R p = plug (ray V p) (feed m Y) := by
    unfold feed ray plug
    strings
  rw [weld, ←Palet.map_seq, e]
  exact plug_le G A _ _ _ _ h

theorem weld_delay_left (t : ℝ) :
    weld G m (G.postpone t A) P = G.postpone t (weld G m A P) := by
  rw [weld,weld,shift_rect,postpone_map]

theorem weld_delay_right (t : ℝ) :
    weld G m A (G.postpone t P) = G.postpone t (weld G m A P) := by
  rw [weld,weld,rect_shift,postpone_map]

theorem weld_sup (P' : G.c.Cut (V ⊗ₒ Y)) :
    weld G m A (P ⊔ P') = weld G m A P ⊔ weld G m A P' := by
  rw [weld,rect_sup,Palet.map_sup]
  rfl

theorem weld_mono {A A' : G.c.Cut X} {P P' : G.c.Cut (V ⊗ₒ Y)}
    (h : A ≤ A') (k : P ≤ P') : weld G m A P ≤ weld G m A' P' :=
  G.c.map_mono _ (G.rect_mono h k)

end Annual

variable {I : Type} {d : Desk I} (R Y F : Cord d)

def twist := same (R*Y*F) (R*F*Y) (fun _ => Annual.spin ..)
  (.of_forall fun _ => mul_right_comm ..)

def toNest := same (R*F*Y) (R*(F*Y)) (fun _ => (tAssoc ..).hom)
  (.of_forall fun _ => mul_assoc ..)

def fromNest := same (R*(F*Y)) (R*F*Y) (fun _ => (tAssoc ..).inv)
  (.of_forall fun _ => (mul_assoc ..).symm)

variable [Rich R] [Rich Y] [Rich F]

private theorem reversible {R Y : Cord d} [Rich R] [Rich Y]
    {f : Reach R Y 1} {g : Reach Y R 1}
    (cancel : ∀ a, g.push (f.push a) = a) (a b) :
    toll (f.push a) (f.push b) = toll a b := by
  have h := f.push_pair a b
  have k := g.push_pair (f.push a) (f.push b)
  rw [cancel,cancel,one_smul] at k
  rwa [le_antisymm_iff, and_iff_left k, ←one_smul ℝ (toll a b)]

theorem double (a) : (twist R F Y).push ((twist R Y F).push a) = a := by
  obtain ⟨A,rfl⟩ := present _ a
  apply post_same
  refine .of_forall fun i => ?_
  change (d.c i).map (Annual.spin ..) ((d.c i).map (Annual.spin ..) _) = _
  rw [←Palet.map_seq,Annual.spin_spin,Palet.map_aid]

theorem twist_toll (a b) :
    toll ((twist R Y F).push a) ((twist R Y F).push b) = toll a b :=
  reversible (double R Y F) _ _

def twistIso : Patch (R*Y*F) ≃o Patch (R*F*Y) where
  toFun := (twist R Y F).push
  invFun := (twist R F Y).push
  left_inv := double R Y F
  right_inv := double R F Y
  map_rel_iff' := by
    intro a b
    change (twist ..).push a ≤ (twist ..).push b ↔ a ≤ b
    rw [←zero_toll,twist_toll,zero_toll]

theorem nest_toll (a b) :
    toll ((toNest R Y F).push a) ((toNest R Y F).push b) = toll a b :=
  reversible (g := fromNest R Y F) (by
    intro x
    obtain ⟨A,rfl⟩ := present _ x
    exact post_same _ (.of_forall fun i => (d.c i).map_hom_inv (tAssoc ..) (A i))) _ _

variable {R Y}

/-- A spectator between the horizontal and satellite wires. -/
def curtain (a : Patch (R*Y)) : Patch (R*F*Y) :=
  twistIso R Y F (wall F a)

theorem curtain_sup (a b : Patch (R*Y)) :
    curtain F (a ⊔ b) = curtain F a ⊔ curtain F b := by
  rw [curtain,wall_sup,OrderIso.map_sup]
  rfl

theorem curtain_inf (a b : Patch (R*Y)) :
    curtain F (a ⊓ b) = curtain F a ⊓ curtain F b := by
  rw [curtain,wall_inf,OrderIso.map_inf]
  rfl

@[simp] theorem curtain_top : curtain (R := R) (Y := Y) F ⊤ = ⊤ := by
  rw [curtain,wall_top,OrderIso.map_top]

theorem curtain_many {J : Type} (s : Finset J) (f : J → Patch (R*Y)) :
    curtain F (s.inf f) = s.inf (fun j => curtain F (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.inf_insert,Finset.inf_insert,curtain_inf,ih]

theorem curtain_lag (t : ℝ) (a : Patch (R*Y)) : curtain F (lag t a) = lag t (curtain F a) := by
  rw [curtain,wall_lag]
  exact (twist R Y F).comm ..

@[gcongr] theorem curtain_le {a b : Patch (R*Y)} (h : a ≤ b) : curtain F a ≤ curtain F b :=
  (twistIso ..).monotone (wall_le _ h)

theorem Thick.curtain {a : Patch (R*Y)} (h : Thick a) : Thick (curtain F a) := by
  obtain ⟨t,ht,k⟩ := h
  exact ⟨t,ht,by simpa only [curtain_lag,curtain_top] using curtain_le F k⟩

theorem curtain_toll (h : Pure F) (a b : Patch (R*Y)) :
    toll (curtain F a) (curtain F b) = toll a b :=
  (twist_toll ..).trans (h.wall ..)

theorem curtain_box (a : Patch R) (b : Patch Y) :
    curtain F (box a b) = box (wall F a) b := by
  obtain ⟨A,rfl⟩ := present _ a; obtain ⟨B,rfl⟩ := present _ b
  exact post_same _ (.of_forall fun i => (Annual.spin_rect (d.g i) (A i) (B i) _).eq)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
