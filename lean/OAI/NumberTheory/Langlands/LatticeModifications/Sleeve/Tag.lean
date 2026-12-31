module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stocking

/-!
# Two tracks joined by beta
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open Cube
open scoped Ac

/-- Observation data at one object. -/
structure Tag (C : Ac) (Z : Type*) where
  v : C
  x : C
  β : Z → Mor v x

namespace Tag

variable {C D : Ac} {Z : Type*}

@[instance_reducible]
def post (V : Tag C Z) (F : AF C D) : Tag D Z := ⟨F V.v, F V.x, fun a => F.map (V.β a)⟩

def Joint (V : Tag C Z) :=
  ∀ {Y : C} {u v : Mor V.x Y}, (∀ a, V.β a ≫ₐ u = V.β a ≫ₐ v) → u = v

structure Move (V W : Tag C Z) where
  v : Mor V.v W.v
  x : Mor V.x W.x

structure Pin (V W : Tag C Z) where
  v : IsoA V.v W.v
  x : IsoA V.x W.x

variable {U V W : Tag C Z}

def Pin.hom (p : Pin V W) : Move V W := ⟨p.v.hom,p.x.hom⟩

namespace Move

def seq (e : Move U V) (f : Move V W) : Move U W :=
  ⟨e.v ≫ₐ f.v, e.x ≫ₐ f.x⟩

def post (e : Move U V) (F : AF C D) : Move (U.post F) (V.post F) :=
  ⟨F.map e.v,F.map e.x⟩

def Paid (e : Move U V) :=
  ∀ a, U.β a ≫ₐ e.x = e.v ≫ₐ V.β a

variable {e : Move U V} {f : Move V W}

lemma Paid.seq (h : e.Paid) (k : f.Paid) : (e.seq f).Paid := by
  intro a
  unfold Move.seq
  dsimp only
  rw [← Mor.seq_assoc,h,Mor.seq_assoc,k,Mor.seq_assoc]

lemma Paid.post (h : e.Paid) (F : AF C D) : (e.post F).Paid := by
  intro a
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
  rw [← F.map_seq,← F.map_seq,h]

lemma x_eq {e' : Move U V} (u : U.Joint) (p : e.Paid) (p' : e'.Paid)
    (same : e.v = e'.v) : e.x = e'.x :=
  u fun _ => by rw [p,p',same]

end Move

variable [Abel C]

structure Share (V : Tag C Z) where
  v : Sb V.v
  x : Sb V.x

namespace Share

def post [Abel D] (S : Share V) (F : AF C D) : Share (V.post F) := ⟨F.sub S.v,F.sub S.x⟩

structure Spans (S : Share V) : Prop where
  spreads (a) : (V.β a).push S.v ≤ S.x
  least {T : Sb V.x} : (∀ a, (V.β a).push S.v ≤ T) → S.x ≤ T

variable {f : Move U V} {S : Share V}

lemma Spans.lower (s : S.Spans) (u : U.Joint) (p : f.Paid) (h : f.v.range ≤ S.v) :
    f.x.range ≤ S.x :=
  buckle_high p u h s.spreads

lemma Spans.upper (s : S.Spans) (p : f.Paid) (h : S.v ≤ f.v.range) :
    S.x ≤ f.x.range :=
  s.least (buckle_low p h)
