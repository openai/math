module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Barometer
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Weather for actual lag placement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


namespace Style

open ArithmeticShtukas

variable (s : Style S)

lemma active : s.maple.active = s.J := by
  funext i
  simp [Maple.active, maple]
  cases s.J i <;> rfl

lemma Ready.ok {s : Style S} (h : s.Ready l) : s.maple.OK where
  rank := s.a.rank_one
  used := by
    obtain ⟨i,e⟩ := h.active
    exact fun _ => ⟨i, ite_eq_left e⟩
  zero := by
    unfold Maple.η
    rw [s.active]
    obtain ⟨m,r⟩ := h.arranged
    exact (r (s.fog p)).blocks.sum_eta

lemma reads (l : S.Scope p) : (s.rig l Unit).Reads s.maple () where
  active := s.active.symm
  step i := by
    change _ = (s.maple.step i).map (l.perm ^ (0:ℤ))
    rw [zpow_zero]
    rfl

lemma contact (l : S.Scope p) (k) :
    (s.rig l Unit).Contact s.maple () false (fun _ => Cyc.base p k) (s.wind p k) := by
  intro i
  change Associated _ ((Witt.frob ^ (0:ℤ)) _)
  rw [zpow_zero, Ledger.assign, wind_eq, colors]
  change Associated _ (Option.getD (Option.map _ (if s.J i then _ else _)) _)
  split
  · have e := Cyc.tag_base_assoc p k
    rw [Cyc.tag_α _ (Cyc.good_base p k).1] at e
    exact e.symm
  · exact Associated.refl _

variable {s} {f : Face} {x : Col → S.clock.Color}


theorem Short.barometer (sh : s.Short p f x) (l : S.Scope p) :
    s.maple.Barometer (s.rig l Unit) () f x (s.near l x) where
  reads := s.reads l
  chamber := sh.clear
  shift i _ := by
    let z : Fold S.Leg := ⟨0,_,s.a.nodup false,s.a.mem false⟩
    have ez : -z.lag p = 0 := by funext; simp [Fold.lag, z]
    rw [s.maple.shear_fold _ _ _ rfl z rfl, ez, ClockData.shift_zero]
  low i h k _ := (sh.band i h _).1

theorem Short.weather [HaveKinematics] (sh : s.Short p f x) (l : S.Scope p) :
    s.maple.Weather f (fun c => S.dial (x c)) (s.rig l Unit) ()
      Dawnfold.Night.f (s.lag l x) (fun k _ => Cyc.base p k) :=
  (sh.barometer l).weather (fun _ _ => .of_forall fun _ => ⟨rfl,rfl⟩)
    (fun _ _ => .of_forall fun k => s.contact l k)

end Style

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
