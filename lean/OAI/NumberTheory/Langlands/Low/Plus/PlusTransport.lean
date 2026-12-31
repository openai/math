module

public import OAI.NumberTheory.Langlands.Low.Plus.PlusPack
public import OAI.NumberTheory.Langlands.Low.Padding.Pad

/-! Diagonal inclusion into an ultrapower pack. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Plus

open scoped Ac

variable {I : Type} (U : UFrame I)

def into (S : Store.{0}) : S.Hom (U.store fun _ => S) where
  region r := U.cls (fun _ => r)
  move m := U.cls (fun _ => m)
  bot := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  tiny h := (U.store_tiny _ _).mpr (.of_forall fun _ => h)
  one := rfl
  mul _ _ := rfl
  act _ _ := rfl
  agree h := (U.store_agree ..).mpr (.of_forall fun _ => h)

variable {S : Store.{0}}

theorem serves {T : Store.{0}} {ρ : T.Hom S} {r : T.Routes} {t : S.Routes}
    (h : ρ.Serves r t) :
    (ρ.seq (into U S)).Serves r (U.routes fun _ => t) where
  region a := U.cls_eq.mpr (.of_forall fun _ => h.region a)
  agree f := (U.store_agree ..).mpr (.of_forall fun _ => h.agree f)

def includeChart (D : ChartBook S) : D.Morphism (book U D) (into U S) :=
  ⟨fun a _ => a, fun _ => rfl⟩

variable {U} {D : ChartBook S}
variable {K C : Ac.{0}} [Tensor K] [Tensor C] {s : SpoolData K}
variable {G : TFun (U.spool fun _ => s) C} {P : PackOn D K}

def enter (G : TFun (U.spool fun _ => s) C) : TFun K (Plus G) :=
  (U.spoolDiagonal s).seq (adapter G)

set_option backward.isDefEq.respectTransparency.types false in
theorem enter_mul (X Y : K) : ((enter G).mul X Y).hom = aid ((enter G) (X ⊗ₒ Y)) := by
  change aid _ ≫ₐ (adapter G).map (aid _) = _
  simp
  rfl

def transport (l : Local G) (p : P.Small s.mass) :
    P.Transport (pack l p) (includeChart U D) (enter G) where
  bat _ := .refl _
  join {a b c} h := by
    change (join l p ((includeChart U D).split h)).hom ≫ₐ aid _ =
      aid (enter G (P.bat a)) ⊗ₐ aid (enter G (P.bat b)) ≫ₐ
        ((enter G).mul _ _).hom ≫ₐ (enter G).map (P.join h).hom
    rw [enter_mul, Mor.seq_aid, tMap_aid]
    erw [Mor.aid_seq, Mor.aid_seq]
    dsimp only [join, vecIso]
    refine l (enter G (P.bat a ⊗ₒ P.bat b)) (enter G (P.bat c)) _ (fun _ => (P.join h).hom) ?_
    filter_upwards with i
    erw [dite_eq_left h]
    rfl
  ren {m a b} h := by
    change (ren l p ((includeChart U D).sends h)).hom ≫ₐ aid _ =
      aid _ ≫ₐ (enter G).map (P.ren h).hom
    rw [Mor.seq_aid, Mor.aid_seq]
    erw [ren_vec l p (fun _ => m) ((includeChart U D).sends h)]
    refine l (enter G (P.bat a)) (enter G (P.bat b)) _ (fun _ => (P.ren h).hom) ?_
    filter_upwards with i
    erw [dite_eq_left h]
    rfl

variable {N : Ac.{0}} [Tensor N]

/-- Track the exact slot family chosen for the deployment.

The whole saturation of wires and slot store is as follows.

* Start with the prescribed pack P, transported on J to wires K.
* Add extra finite slots to it, in tandem.
* Take U repetitions: supports in each repetition independently.
  This gives wires Plus G, battery family, diagonal marking with the
  canonical battery identifications.
* Use the full realization into C.
-/
inductive Slotwise (G : TFun (U.spool fun _ => s) C) (P : PackOn D N) (J : TFun N K) :
    {A : Ac.{0}} → [Tensor A] →
    TFun A C → TFun (U.spool fun _ => s) A → (f : TFun K A) →
    {T : Store.{0}} → {B : ChartBook T} →
    {R : PackOn B A} → {ρ : S.Hom T} → {g : D.Morphism B ρ} →
    P.Transport R g (J.seq f) → Prop where
  | padded (l : Local G) {κ : Type} (L : PackOn (Slots.book κ) K)
      (p : ((P.after J).tandem L).Small s.mass)
      (_ : ((P.after J).tandem L).Rich s.mass) :
      Slotwise G P J (full G) (adapter G) (enter G)
        ((Padding.transport P J L).seq (transport l p))

end OAI.NumberTheory.Langlands.Low.Plus
