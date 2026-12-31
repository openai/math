module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.SnowCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Harvest

/-!
# Criterion to start every sweep
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

open Probe Quilt Matches DG _root_.CategoryTheory

variable [Db.Law] [RoofLaw] [BUP.Law] [H.st.U.CI]
variable {d : A → ℕ} {D : DGCat.{0}}
variable (j : (cpx (Raw H v) ⇉ D).Obj)

abbrev weather (U : UFrame I) (v : Viewer M) := harbor U (LampYear v)

variable (Ω : (D ⇉ Probe.cat ℚ d (weather H.st.U v).sea).Obj)
variable (J : (D ⇉ Probe.cat ℚ (Sum.elim d d) (weather H.st.U v).sea).Obj)

/-- Face displays pulled back to the wide and seed inventories. -/
def Blizzard (g : Glacier H r) : Prop :=
  ∀ t : Tilt H.st.U H.region, ∃ W : I → Heart,
    Nonempty (Magazine W (g.crop v d)
      (t.shift g.good ⋙ cpx.ι _ ⋙ j.h ⋙ Ω.h ⋙ facet d r.patch _)
      (t.shift g.s.good ⋙ cpx.ι _ ⋙ j.h ⋙ J.h ⋙ Shuttle.duet d r.patch _))

variable [RangeLaw.{0}]

lemma Blizzard.cabinet {g : Glacier H r} (b : Blizzard j Ω J g) (t) :
    ∃ W : I → Heart, Nonempty (Cabinet (b := harbor H.st.U W)
      (g.crop v d) ((cpx.map (Tilt.shift (r:=⊤) t g.good)).h ⋙ j.h) Ω J) := by
  obtain ⟨W,⟨k⟩⟩ := b t
  refine ⟨W, Magazine.cabinet _ _ _ ?_⟩
  rw [← Functor.assoc (cpx.ι _) ((cpx.map _).h ⋙ _),
    ← Functor.assoc (cpx.ι _) ((cpx.map _).h ⋙ _),
    ← Functor.assoc (cpx.ι _), cpx.ι_map]
  have h : g.widen v ⋙ t.shift g.good = t.shift g.s.good := rfl
  simp only [Functor.assoc]
  rw [← Functor.assoc (g.widen v), h]
  exact k

variable [Stable D] {P : Price D.triCat} {ζ : A → ℂ}
variable [PricingAPI] [SubLine.PatchAPI.{0}] [RegionAPI]
variable [StrictifyLaw] [SubLine.TipAPI.{0}]

/-- Generation given blizzards for guarded schedules. -/
theorem avalanche [Thermal] [BroadAPI.{0}]
    (h : Spring P ζ Ω J) (dc : P.DirectComplete)
    (face : H.st.F.Nonempty) (sub : A ⊆ H.st.F) (slots : A.slots = H.st.F.slots)
    (fence : I → Tokens) (valid : ∀ᶠ i in H.st.U.f, fence i ⊆ (H.st.K i).tokens)
    (spare : BatchSpare H.st.U fence)
    (raw : ∀ {q : ℤ} {r : Run A q} (g : Glacier H r),
      (∀ᶠ i in H.st.U.f, fence i ⊆ g.G i) → Blizzard j Ω J g)
    (θ : (Col → ℚ) → ℝ)
    (cost : ∀ w, A.supports w → θ w = right d ζ (real (A.pack w))) :
    Climate j A P θ := by
  intro l u sl su lu p q pay X x
  obtain ⟨ac,e⟩ := BroadAPI.exists_broad (G:=ℚ) d d (weather H.st.U v).sea
  rw [cost _ sl] at pay
  obtain ⟨r,r1,r2,rfl,ticket,bath⟩ := Thermal.bathe h ac q p (A.pack l) (A.pack u)
    (fun i => lu i i.property) pay X
  have lo : l ≤ floor r := sl.extend_pack.ge.trans (A.extend_mono (fun i => (r1 i).le))
  have hi : ceiling r ≤ u := (A.extend_mono (fun i => (r2 i).le)).trans su.extend_pack.le
  refine ⟨c r, fence, fun _ => A.supports_extend _, c_mono r, valid, spare, ?_⟩
  intro G guard Z T sched s full t Y z
  let g : Glacier H r :=
    ⟨face,sub,slots,G,Z,T,sched,s,⟨fun a h => (neg_le_neg lo).trans (full.range a h),full.layers⟩,
      fun a h i => (neg_lt_neg (r1 i)).trans_le (full.range _ h i)⟩
  obtain ⟨W,⟨k⟩⟩ := Blizzard.cabinet j Ω J (raw g guard) t
  unfold Flakes
  -- Supply the site-yard linear category explicitly to avoid slow defeq
  -- with the copy inferred via `g.s` instead of `s`.
  refine (@Cabinet.harvest _ _ _ _ _ _ _ _ (s.yard v) _ inferInstance inferInstance inferInstance)
    (W:=Raw H v) _ j k e bath _ ?_ (t.shift s.good) rfl Y (s.push t Y) rfl dc ticket x z
  · intro n h a u
    obtain ⟨grown,l,r⟩ := Glacier.Cell.grown g u
    exact ⟨_,(t.shift g.good).obj a,h,grown,⟨(neg_le_neg hi).trans l,r.trans (neg_le_neg lo)⟩,rfl⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
