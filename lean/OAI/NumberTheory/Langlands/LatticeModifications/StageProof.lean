module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorStage
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Stocks
import OAI.NumberTheory.Langlands.LatticeModifications.Safe

/-!
# Actor years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

open Costume Supply Dust Emission PIT Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {I : Type} {T : Theme I}

private lemma isoAE {C : Ac} {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    (h : ArrowEq f g) : g.IsIso → f.IsIso := by cases h; exact id

lemma Costume.Staffed.balanced [ActionRealization.{0}] {x : Costume E S}
    (hx : x.Staffed) (v : x.View) : (x.lamp v).Balanced where
  toGood := x.a.lamp_good v
  supply := hx.supply
  spread := x.a.spread
  runs := ⟨((x.socket v).exists_power (x.a.backlit v)).choose⟩
  roof := (x.a.backlit v).cover
  dark _ := rfl
  scale := x.a.scale _
  factor := rfl
  unit := x.a.lamp_unit v

private lemma staged [ChartKit] [ActionRealization.{0}] {x : Costume E S}
    (e : E.On) (r : x.Ready) (v : x.View) : x.Staged v where
  stocks := r.stocks e v
  balanced := r.balanced v
  wide a := ⟨_, (r.rank _).trans (e.aux (x.B.rank_nonneg a))⟩
  on s := (Book.grade_spec (r.safe s).book).1
  focused s := (r.safe s).focused
  yawns s := by
    rintro A a _ _ ⟨p,w,h,rfl⟩
    exact ⟨_,_,_, r.bill_split s a p, h.map _ r.rank,rfl⟩
  slotSplit s _ _ _ c sub d :=
    isoAE ((r.safe s).agrees.mul c sub)
      (Tray.slotSplit s.names (r.valid _ s).signed_sep c sub d)


private lemma quarter (U : UFrame I) (p : Set ℕ) (k : ℕ) (h : k < 4)
    (s : ∀ n, n % 4 = k → n ∈ p) : ManyRoles U (fun _ => p) := by
  refine ⟨7, .of_forall fun _ n => ⟨(n/4)*4 + 4 + k, s _ ?_, ?_, ?_⟩⟩ <;> omega

theorem stageKit_of [ChartKit] [ActionRealization.{0}] : StageKit where
  staged := staged
  equipped {K _ E I T y} e r v U :=
    have hv i := staged e (r i) (v i)
    { scenery := {
        rolesSeed := quarter U seedRoles 0 (by decide) (fun _ => id)
        rolesTest := quarter U testRoles 1 (by decide) (fun _ => id)
        roles_disjoint := .of_forall fun _ => Set.disjoint_left.mpr fun _ h k =>
          Nat.zero_ne_add_one _ (Eq.trans (Eq.symm h) k)
        regionSeed := .of_forall fun i => (r i).seeds
        regionTest := .of_forall fun i => (r i).tests
        region_disjoint := .of_forall fun i => (r i).separate
        aux := .of_forall fun i _ h => (r i).aux e h.le
      }
      lamp := fun i => (hv i).balanced
      stocks := .of_forall fun i => (hv i).stocks
      roomy := {
        roles := quarter U (seedRoles ∪ testRoles)ᶜ 2 (by decide) fun n h => by
          simp [seedRoles,testRoles,h]
        region := .of_forall fun i => (r i).room
      }
    }

end OAI.NumberTheory.Langlands.LatticeModifications
