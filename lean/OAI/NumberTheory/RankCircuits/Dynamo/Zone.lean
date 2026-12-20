/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Spare
public import OAI.NumberTheory.RankCircuits.Dynamo.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def firstLevel : Level := ★[p:=levelCount_pos](⟨0,p⟩)
@[simp] theorem first_zero : hval firstLevel = 0 := by unfold firstLevel; standardize; rfl

namespace Hist

def Zone (a : Hist) (i : ℕ) (h : Hist) : Prop :=
  a.Prefix h ∧ h.len ≤ a.len + chipN i

theorem zone_self (a i) : Zone a i a :=
  ⟨Hist.refl _,by xrtrop +cash⟩

variable {a : Hist} {i j : ℕ}

theorem Zone.lift {b : Bay} {h} (w : b.root.Zone i h) :
    b.Basin i (.mk h b.level) := by
  constructor
  · exact ⟨by simpa using w.1,by simp [Bay.ht]⟩
  simp only [Bay.span,Bay.mass,Bay.level_mk,Bay.root_mk,Bay.ht]
  xrtrop +cash [w.2]

theorem project {b c : Bay} (w : b.Basin i c) : b.root.Zone i c.root :=
  ⟨w.1.1,by xrtrop +cash [w.2,w.1.2] unfold [Bay.span,Bay.mass]⟩

theorem Zone.weaken {h} (w : a.Zone i h) (g : i < j) : a.Zone j h :=
  ⟨w.1,by xrtrop +cash [w.2,chip_gap g]⟩

def Safe (a : Hist) (i : ℕ) : Prop := ∀ ⦃h⦄, a.Zone i h → h.OK

private theorem kind_mesh (p : 200 < i) : Mesh i (fun k l : Kind => k = l) := by

  let u : HFinset Kind := ★(Finset.univ)
  refine ⟨u,?_,fun k => ⟨k,by unfold u; standardize; simp,rfl⟩⟩
  have : HFinset.card u = levelCount * 2 := by unfold u; standardize; simp
  rw [this]
  xrtrop +cash [chip_gap (show 200 < i+1 by omega)]

theorem Safe.pick (ok : a.Safe j) (gap : i+2 < j) (big : 200 < i)
    {I : NSA.Obj.{0}} {R : I → I → Prop} (mesh : Mesh i R)
    (f : Hist → Row → I → 𝕜) (l : Legal f) (cf : Code f)
    (sym : ∀ h, h.OK → ∀ r s, kind r = kind s → h.Fresh r → h.Fresh s →
      ∀ x, f h s x = f h r x)
    (bound : ∀ h, h.OK → ∀ r, h.Fresh r → ∀ x, 0 ≤ f h r x ∧ f h r x ≤ rQ i)
    (approx : ∀ h, h.OK → ∀ r, h.Fresh r → ∀ x y, R x y → f h r x =ₐ[rQ i] f h r y)
    (step : ∀ h c r, a.Zone j h → a.Zone j (h.snoc c) → (h.snoc c).Fresh r →
      ∀ x, f (h.snoc c) r x ≤ₐ[rQ j] f h r x) :
    ∃ b : Hist, b.Safe i ∧ (∀ ⦃h⦄, b.Zone i h → a.Zone j h) ∧
      (∀ ⦃h c r⦄, b.Zone i h → b.Zone i (h.snoc c) → (h.snoc c).Fresh r →
        ∀ x, f (h.snoc c) r x =ₐ[rQ i] f h r x) := by

  let A := Bay.mk a firstLevel
  have zone {b} (w : A.Basin j b) : a.Zone j b.root := by simpa [A] using project w
  have safe {b} (w : A.Basin j b) := ok (zone w)

  obtain ⟨b,sub,fix⟩ := ((kind_mesh big).prod mesh).picker gap (a:=A)
    (fun b x => f b.root (spare b.root (ifst x)) (isnd x))
    (by legal)
    (by
      have : topS.Small Level := Scale.small_hFin (by trop)
      have t : Code (fun b : Bay => spare b.root) := by
        have : topS.Small Row := ⟨inferInstance, by trop [row_card_bound]⟩
        apply code_pi; exact encodeSmall _
      code_via [t,cf.pull Bay.root]; intro _ _ e u; rw [e,u])
    (fun _ w _ => bound _ (safe w) _ ((safe w).spare _) _)
    (by
      rintro _ w x y ⟨e,r⟩
      rw [e]; exact approx _ (safe w) _ ((safe w).spare _) _ _ r)
    (by
      rintro d w e z (⟨t,_⟩|⟨c,t,_⟩) x
      · rw [t]; trop
      have u := zone z
      rw [t] at u ⊢
      have y := (ok u).spare (ifst x)
      have a0 := safe w
      rw [sym _ a0 _ _ (by simp) ((d.root.snoc_prefix c).fresh y)
        (a0.spare (ifst x))]
      exact step _ _ _ (zone w) u y _)
  have iz {h} (w : b.root.Zone i h) : a.Zone j h := by simpa using zone (sub _ w.lift)
  refine ⟨_,fun _ w => ok (iz w),@iz,?_⟩
  intro h c r w z y x
  have u := ok (iz z)
  have v := ok (iz w)
  rw [sym _ u _ _ (by simp) (u.spare (kind r)) y,
    sym _ v _ _ (by simp) (v.spare (kind r)) ((h.snoc_prefix c).fresh y)]
  simpa using fix _ z.lift _ w.lift (ipair (kind r) x)

end Hist
end OAI.NumberTheory.RankCircuits.Dynamo
