module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DayCash.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust

/-!
# Coupon to lease to age
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open PIT Supply Fire Filter

/-- Key endorsement service needed here, requested from Office layer.
Bare office at balanced lamp; ordinary KS suffices for a motion on steps.
-/
class BareRunLaw : Prop where
  pay {I : Type} {s : Station I} {M : Machine I} {v : Viewer M} :
    Aboard s v.lamp →
    (∀ i, (v.lamp i).Balanced) →
    ∀ {fee : Entry I Idle} {n} {Y : Fin n → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (Y j) E},
      Schedule.SetUp s fee Y E →
      Quiet s Y →
      (∀ x, OrdKS s x (fun _ => (⊤ : Plate v.lamp)) (fun _ => ⊥) f) →
      RunsFee s s.Open (bareOffice s.F v).duo (bareHead s.F)
        fee.width fee.yaw (fun j => Op.ofStep (f j))

/-- Needed from Weave algebra. -/
class WeaveWriteLaw : Prop where
  written {N : Ac.{0}} [Tensor N] {T : Tray} {R : Graded N Grade}
      {w : Dust.Weave N Badge} :
    T.Names → w.Valid T.badges → w.Flat T.badges →
    Book.Agrees T.kit.tokens R.book (T.weaveBook w) →
    Written T w.b R

section
variable {N : Ac.{0}} [Tensor N] {R : Graded N Grade}
variable {A : Finset Token} {x : Spigot (R.book.v A)} {p : ButtonPass R} {k : ℕ} {u : Qty}


lemma ButtonPass.wreath_width (w : R.book.Twisted p k A x)
    (g : ∀ B y, p B y → B.width = u) :
    Tokens.width A = k • u := by
  induction w with
  | atom a => rw [one_smul]; exact g _ _ a
  | pair e _ _ z s => rw [←e.eq,Tokens.width_union e.disj,z,s,add_smul]

lemma ButtonPass.wreath_cash {ρ : N → ℝ} (w : p.Wreath k A x)
    (g : ∀ B y, p B y → B.Steps ∧ Open ρ y ∧ B.width = u) :
    StepsOf R ρ (Tokens.width A) k k A x := by
  apply w.mono
  intro B y a
  obtain ⟨s,t,b⟩ := g B y a
  exact ⟨s,t,by rw [b,wreath_width w (fun _ _ p => (g _ _ p).2.2)]⟩

end

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {d : Deck U}
    {F : Face} {m : T.Records} {p : x.Buttons} {δ : ℕ} {w : (x.machine m).Back}
    {r : I → Vacuum.RateCard} {vol : (Col → ℝ) → ℝ}

variable (h : x.Morning U d F m p δ w r vol)
include h

lemma Morning.written [WeaveWriteLaw] :
    ∀ᶠ i in U.f, Written (d.tray i) (w i).b ((x.machine m).R i) := by
  filter_upwards [h.ready.stock,h.flat,h.grade] with i s f g
  exact WeaveWriteLaw.written (h.ready.valid.tray_names _) s.valid f g


local notation "dim" => fun _ : ℕ => δ

lemma Morning.sun [WeaveWriteLaw] [GapKit] [BareRunLaw]
    (aboard : Aboard (m.station U F) (x.lamp m))
    (lp : ∀ i, (x i).lamp.Balanced) :
    x.HighSun U p dim m F := by
  intro w ray
  constructor
  · refine ⟨ray.nonneg,ray.supports,one_smul ℚ w,?_⟩
    exact funext fun _ => one_smul ℚ w
  intro E _ k _ t pos q slice
  obtain ⟨Y,radii,setup,runs⟩ := slice
  obtain ⟨f,u,_,v⟩ := runs (fun _ => ())
  have z : ∀ᶠ i in U.f,
      CashWind ((x.machine m).R i) (x i).bench.rank (count (k i) t)
        (fun j => Y j i) (Forge.mixer f i) := by
    filter_upwards [v,h.yawning] with i g y
    obtain ⟨_,mix,mul⟩ := g
    refine ⟨_,mix,fun j => ButtonPass.wreath_cash (mul j)
      (u:=mesh (k i) • w) ?_⟩
    rintro B b ⟨chip,_,allowed⟩
    exact ⟨chip.steps rfl,y B chip.legal (chip.steps rfl) b allowed,chip.width⟩
  have ks := DayCash.ks lp h.ready.valid h.kit h.scale h.ready.sorted h.written
    h.cinders ray (by simp [axis,Qty.height,Nat.mul_comm]) pos setup z
  refine ⟨Y,radii,setup.usage.toAllowed,
    ⟨setup.usage.spare.roleSpare,setup.usage.regular⟩,
    fun j => Op.ofStep (f j),?_,BareRunLaw.pay (v:=x.viewer m) aboard lp setup ?_ ks⟩
  · filter_upwards [u] with _ e _ _ g
    obtain ⟨_,a⟩ := e _ _ g
    exact ⟨_,a _ rfl⟩
  · exact fun j => z.mono (fun _ ⟨_,_,s⟩ => (s j).steps.plain)

end Emission.Years

theorem morningLaw [Vacuum.VacuumKit] [WeaveWriteLaw] [GapKit] [BareRunLaw] : MorningLaw where
  age := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h a ne decks sound
    have p := h.toThermal.positive ne
    refine ⟨a,ne,decks,sound,⟨_,p⟩,h.sun ?_ a.lamp⟩
    exact {
      toAdjusted := Theme.Records.adjusted decks
      furnished i := (a.lamp i).toFurnished
      bound := ⟨_,.of_forall fun i => (a.lamp i).unit.le⟩
      positive := ⟨_,p⟩
      full i := (a.lamp i).toFull
    }

end OAI.NumberTheory.Langlands.LatticeModifications
