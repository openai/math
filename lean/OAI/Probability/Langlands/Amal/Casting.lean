module

public import OAI.Probability.Langlands.Amal.Bridge
public import OAI.Probability.Langlands.Amal.Relay
public import OAI.Probability.Langlands.Amal.Aim
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.ArrowRank

/-!
# Routing of aim points
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Filter Bridge
variable {A B : Ac.{0}} [Tensor A] [Tensor B]
variable {R C X Y D E : A} {ι : Type} {l : Filter ι}

theorem Aim.send_map [Abel A] [Measured A] [TensorMeasured A]
    {a : ι → Mor X X} {p} (h : Aim l a p) (P : Port X Y) :
    Aim l (send P ∘ a) (send P p) := by
  cases P; rename_i Z i
  apply h.map _ (send_seq _) (len A Z)
  intro x
  rw [← rk_iso i i (eq_send ..),rk_tensor_map,Length.rk_aid,mul_comm]

theorem place_send {w : Ctx Bool} (e : edge.Emb w) (p : Mor (R ⊗ₒ C) (R ⊗ₒ C)) :
    place p e = send (e.port (obj R C)) p := (send_mk ..).symm

theorem Aim.place_map [Abel A] [Measured A] [TensorMeasured A]
    {a : ι → Mor (R ⊗ₒ C) (R ⊗ₒ C)} {p} (h : Aim l a p)
    {w : Ctx Bool} (e : edge.Emb w) :
    Aim l (fun i => place (a i) e) (place p e) := by
  simp only [place_send]; exact h.send_map _

theorem atSplit_send (p : Mor (R ⊗ₒ C) (R ⊗ₒ C)) (e : IsoA D (C ⊗ₒ E)) :
    atSplit p e = send (.mk E ((tAssoc ..).trans ((IsoA.refl R).tensor e.symm))) p := by
  simp [atSplit,send_mk]

theorem atSplit_pair (a : Mor R R) (b : Mor C C) (e : IsoA D (C ⊗ₒ E)) :
    atSplit (a ⊗ₐ b) e = a ⊗ₐ send (.mk E e.symm) b := by
  rw [atSplit_send,send_eq,IsoA.trans_hom,IsoA.tensor_hom,IsoA.refl_hom,← Mor.seq_assoc,
    tAssoc_nat,Mor.seq_assoc,Mor.seq_assoc,tMap_seq_tMap,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq,
    eq_send _ e.symm b]

def splitIso (j : TFun A B) (e : IsoA D (C ⊗ₒ E)) : IsoA (j D) (j C ⊗ₒ j E) :=
  (j.iso e).trans (j.mul _ _).symm

theorem splitIso_id (e : IsoA D (C ⊗ₒ E)) : splitIso (.id A) e = e := IsoA.ext (Mor.seq_aid _)

theorem map_send (j : TFun A B) (e : IsoA D (C ⊗ₒ E)) (b : Mor C C) :
    j.map (send (.mk E e.symm) b) = send (.mk (j E) (splitIso j e).symm) (j.map b) := by
  symm; rw [send_eq]
  change _ ≫ₐ (j.mul _ _).hom ≫ₐ j.map e.symm.hom =
    ((j.mul _ _).hom ≫ₐ j.map e.symm.hom) ≫ₐ _
  rw [← Mor.seq_assoc,j.mul_nat_right,Mor.seq_assoc,Mor.seq_assoc,← j.map_seq,eq_send,j.map_seq]

variable {M : Type} [Monoid M]

theorem eval_relay (T : Env M B) (j : TFun A B) (e : IsoA D (C ⊗ₒ E)) (f : Arr M C C) :
    T.eval j (relay (.mk E e.symm) f) = atSplit (T.eval j f) (splitIso j e) := by
  induction f using Alg.ind with
  | atom => rw [relay_atom,Env.eval_atom,Env.eval_atom,atSplit_pair,map_send]
  | add => simp only [map_add,Env.eval_add, *, atSplit_send,send_add]

theorem Aim.relay_map [Abel B] [Measured B] [TensorMeasured B]
    (T : Env M B) (j : TFun A B) (e : IsoA D (C ⊗ₒ E)) (f : ι → Arr M C C)
    {p} (h : Aim l (fun i => T.eval j (f i)) p) :
    Aim l (fun i => T.eval j (relay (.mk E e.symm) (f i)))
      (atSplit p (splitIso j e)) := by
  simp only [eval_relay,atSplit_send]; exact h.send_map _

end OAI.Probability.Langlands.Amal
