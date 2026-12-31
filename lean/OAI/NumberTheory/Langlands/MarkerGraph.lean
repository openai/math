module
public import OAI.NumberTheory.Langlands.TensorPP.ArrayPortPP
public import OAI.NumberTheory.Langlands.Port.TensorEnd
public import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Graphs of external morphisms on arrays

For use constructing Actuators via array PP systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet
open scoped Ac

variable {C D E : Ac.{0}}

namespace PP

section

variable (S : PP D) (F : AF C D) {a b c : C}

/-- Graph relation in pulled-back system, for an external morphism. -/
def outerGraph (f : Mor (F a) (F b)) : (S.pull F).pred (bip a b) :=
  S.pre (F.map bip.fst ≫ₐ f - F.map bip.snd) ⊥

theorem mem_outerGraph (M : S.Model) (f : Mor (F a) (F b)) (z) :
    (M.pull F).mem (S.outerGraph F f) z ↔
      M.act f ((M.pull F).act bip.fst z) = (M.pull F).act bip.snd z := by
  change M.mem (S.pre ..) z ↔ M.act f (M.act (F.map bip.fst) z) = M.act (F.map bip.snd) z
  simp; exact sub_eq_zero

theorem pair_mem_outerGraph (M : S.Model) (f : Mor (F a) (F b)) (x y) :
    (M.pull F).mem (S.outerGraph F f) ((M.pull F).pair x y) ↔ M.act f x = y := by
  rw [mem_outerGraph]; simp

theorem outerGraph_map (f : Mor a b) :
    S.outerGraph F (F.map f) = (S.pull F).graph f := by
  rw [(S.model.pull F).eq_iff]; intro z
  erw [mem_outerGraph, RawPP.Model.mem_graph]
  rfl

theorem outerGraph_seq (f : Mor (F a) (F b)) (g : Mor (F b) (F c)) :
    S.outerGraph F (f ≫ₐ g) = (S.pull F).seq (S.outerGraph F f) (S.outerGraph F g) := by
  rw [(S.model.pull F).eq_iff]; intro z
  erw [mem_outerGraph, RawPP.Model.mem_seq]
  simp [pair_mem_outerGraph]

theorem image_outerGraph (f : Mor (F a) (F b)) (x : (S.pull F).pred a) :
    (S.pull F).image (S.outerGraph F f) x = S.map f x := by
  rw [(S.model.pull F).eq_iff]; intro z
  erw [RawPP.Model.mem_image]
  simp only [pair_mem_outerGraph]
  exact (S.model.mem_map f x z).symm

theorem app_outerGraph {T : PP E} (G : AF D E) (H : S.Hom (T.pull G))
    (f : Mor (F a) (F b)) :
    H (S.outerGraph F f) = T.outerGraph (F.seq G) (G.map f) := by
  rw [outerGraph, H.app_pre, H.app_bot]
  change T.pre (G.map _) ⊥ = _
  rw [G.map_sub, G.map_seq]
  rfl

theorem iso_outerGraph {G : AF C D} (u : AI F G) (f : Mor (F a) (F b))
    (g : Mor (G a) (G b)) (h : f ≫ₐ (u.app b).hom = (u.app a).hom ≫ₐ g) :
    S.map (u.app _).hom (S.outerGraph F f) = S.outerGraph G g := by
  have hn : (F.map (@bip.fst _ a b) ≫ₐ f - F.map bip.snd) ≫ₐ (u.app b).hom =
      (u.app _).hom ≫ₐ (G.map bip.fst ≫ₐ g - G.map bip.snd) := by
    rw [Mor.sub_seq, Mor.seq_sub, Mor.seq_assoc, h, ← Mor.seq_assoc, u.natural,
      Mor.seq_assoc, u.natural]
  rw [outerGraph, S.map_hom_pre _ _ hn, S.map_bot]
  rfl

end

section

variable (S : PP C) (F : AF Mat C) {a b : Mat}

/-- Graph in array PP system of an external endomorphism (at base coordinate). -/
def arrayGraph (f : Mor (F Mat.one) (F Mat.one)) (a : Mat) :
    (S.pull F).pred (bip a a) :=
  S.outerGraph F (Mat.lift F F f a)

variable (f g : Mor (F Mat.one) (F Mat.one))

theorem arrayGraph_aid (a : Mat) :
    S.arrayGraph F (aid _) a = (S.pull F).graph (aid a) := by
  rw [← S.outerGraph_map, F.map_aid, arrayGraph, Mat.lift_aid]

theorem arrayGraph_seq (a : Mat) :
    S.arrayGraph F (f ≫ₐ g) a = (S.pull F).seq (S.arrayGraph F f a) (S.arrayGraph F g a) := by
  rw [arrayGraph, arrayGraph, arrayGraph, ← S.outerGraph_seq, Mat.lift_seq]

theorem arrayGraph_nat [QLinear C] (d : Mor a b) :
    (S.pull F).seq (S.arrayGraph F f a) ((S.pull F).graph d) =
      (S.pull F).seq ((S.pull F).graph d) (S.arrayGraph F f b) := by
  rw [arrayGraph, arrayGraph, ← S.outerGraph_map, ← S.outerGraph_seq, ← S.outerGraph_seq,
    Mat.lift_nat]

theorem app_arrayGraph {T : PP D} (G : AF C D) (H : S.Hom (T.pull G)) (a : Mat) :
    H (S.arrayGraph F f a) = T.arrayGraph (F.seq G) (G.map f) a := by
  rw [arrayGraph, S.app_outerGraph, arrayGraph]
  congr 1
  simp only [Mat.lift, G.map_sum, G.map_seq]
  rfl

theorem iso_arrayGraph [QLinear C] {G : AF Mat C}
    (u : IsoA (F Mat.one) (G Mat.one)) (g : Mor (G Mat.one) (G Mat.one))
    (h : f ≫ₐ u.hom = u.hom ≫ₐ g) (a : Mat) :
    S.map (Mat.lift F G u.hom _) (S.arrayGraph F f a) = S.arrayGraph G g a :=
  S.iso_outerGraph F (Mat.liftAI F G u) _ _ <| by
    change _ ≫ₐ Mat.lift F G u.hom a = Mat.lift F G u.hom a ≫ₐ _
    rw [Mat.lift_seq, Mat.lift_seq, h]

end
end PP

namespace TensorPP

variable [Tensor C] [QLinear C] {S : PP C} (T : TensorPP S.toRawPP)
  (F G : AF Mat C) {a : Mat}

theorem image_arrayGraph_iso (u : IsoA (F Mat.one) (F Mat.one)) (x : (S.pull F).pred a) :
    (S.pull F).image (S.arrayGraph F u.hom a) x = T.arrayPort F F (.ofIso u) x := by
  change _ = T.port (Mat.liftPort F F (.ofIso u) a) x
  rw [PP.arrayGraph, S.image_outerGraph, Mat.liftPort_ofIso, port_ofIso]
  rfl

theorem arrayPort_arrayGraph (p : Port (F Mat.one) (G Mat.one))
    (f : Mor (F Mat.one) (F Mat.one)) (a : Mat) :
    T.arrayPort F G p (S.arrayGraph F f a) = S.arrayGraph G (p.insert f) a := by
  induction p with | mk Z u =>
  change T.port (Mat.liftPort F G (.mk Z u) (bip a a)) (S.arrayGraph F f a) = _
  rw [Mat.liftPort_mk, port_mk]
  let H := F.seq (tRight Z)
  change S.map (Mat.lift H G u.hom (bip a a)) (T.cylHom Z (S.arrayGraph F f a)) = _
  have : T.cylHom Z (S.arrayGraph F f a) = S.arrayGraph H ((tRight Z).map f) a :=
    S.app_arrayGraph F f (T := S) (tRight Z) (T.cylHom Z) a
  rw [this]
  exact S.iso_arrayGraph H _ u _ (Port.hom_insert_mk Z u f).symm _

end TensorPP

end OAI.NumberTheory.Langlands
