module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Placed
import OAI.NumberTheory.Langlands.LatticeModifications.Net

/-!
# Footprint reach

Any array of poses in these windows meets the sky-reaching criterion.
At any fixed positive basin width, Footprint poses uniformly
satisfy the mooring condition at some finite tier. They
hit the basin price even after synchronization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Wall Drift FieldSetup Scope.Quake Filter _root_.Topology Tags.String
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

omit [GenericKit] [VelocityKit] in
private lemma rigid {q : l.Quake} (o : q.shape.Ordinary) (x : q.Pair) {Z : Sort*}
    (P : ∀ q : l.Quake, q.String false → Z) (s t) :
    P (q.solo s) (x.string s) = P (q.solo t) (x.string t) := by
  have : ∀ i j, Ident i j → P (q.solo s) i = P (q.solo t) j := by
    rw [(same_of o s t).solo_eq]
    intro i j e
    rw [e.eq]
  have e := ordinary_pair o x s t
  exact this _ _ ⟨e.lat,e.aux⟩

namespace Hall
variable {h : Hall u l}

lemma tune_ord (o : (h.y h.j).Ordinary) (z) {i} (y : (h.venue i).Pair) (s t) :
    h.tune z y s = h.tune z y t :=
  rigid (q:=h.venue i) o y
    (fun q x => (⟨x,y.label⟩ : q.Site false).songs (h.color z i) (h.r.micro i z)) s t

namespace Radial

variable (m : Radial h) (w : h.shape.Depths) (C : ℝ)


def aboard (i) (x : h.pose i) : Prop :=
  ∃ y : (h.venue i).Pair, poise y = x ∧ ∃ j,
    LinkBox ((C • w) ()) (y.string false) (radio (m.r.root j)) ∧
    y.label ∈ (m.r.foot j).trace

variable {m w C}

lemma rate_le (slow : Speed (h:=h) w) (cp : 0 < C) (j) :
    (C • w) () j ≤ C := by
  simpa using mul_le_mul_of_nonneg_left (show w () j ≤ 1 from slow.slow () j) cp.le


variable [HaveLocale]

private lemma home (ok : S.OkLie) (ho : (h.y h.j).Ordinary) (m : Radial h)
    (slow : Speed (h:=h) w) (cp : 0 < C) :
    u.U.sees {x | m.aboard w C x.1 x.2} ⊆ h.home := by
  obtain ⟨d,pos,le⟩ : ∃ d > (0 : ℝ), ∀ j, d ≤ (C • w) () j := by
    have e : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ j, d ≤ (C • w) () j :=
      eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds <|
        ge_mem_nhds (mul_pos cp ((slow.native ()).pos j))
    exact (Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin) e).exists
  have anc : ∀ᶠ n in atTop, ∀ j, (radio (m.r.root j)).Anchored d n := by
    let := Scope.tilt_separable p
    exact eventually_all.mpr fun _ => often_anchor ..
  have sm : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)⁻¹ ≤ d := by
    simp only [← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds pos)
  obtain ⟨n,sm,anc,lev⟩ := (sm.and (anc.and m.r.eventually_level)).exists
  intro s hs
  refine Station.mem_home.mpr ⟨n,?_⟩
  change ∀ᶠ x in s.f, _ at hs
  filter_upwards [hs]
  rintro ⟨i,x⟩
  change m.aboard w C i x → h.r.Quay h.A n i x
  rintro ⟨y,rfl,j,box,trace⟩
  have sy : Synch d (y.string false) (radio (m.r.root j)) := box.mono le
  have where_ (z : h.A.slots) : z = h.seat :=
    Subtype.ext (Finset.mem_singleton.mp (h.slots ▸ z.property))

  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z
    rw [where_ z]
    refine ⟨(lev j).2 trace,fun b => ?_⟩
    exact (rigid (q:=h.venue i) ho y (fun _ x => x.Bounded n) false b).mp
      ((sy.bounded_iff pos).mpr (lev j).1)
  · intro z _
    exact (ok.chartAt_ok _).one_mem (by positivity)
  · intro z
    rw [where_ z]
    intro b
    exact ((rigid (q:=h.venue i) ho y (fun _ x => x.Anchored d n) false b).mp
      (sy.anchor_iff.mpr (anc j))).mono sm le_rfl


lemma reaches (ok : S.OkLie) (ho : (h.y h.j).Ordinary) (g : m.Clean)
    (slow : Speed (h:=h) w) (cp : 0 < C) (cl : C ≤ 1) :
    u.U.sees {x | m.aboard w C x.1 x.2} ⊆ m.reach w C := by
  intro s hs
  refine ⟨home ok ho m slow cp hs, ?_⟩
  change ∀ᶠ x in s.f, _ at hs
  filter_upwards [hs] with x hx z hz
  obtain ⟨y,e,j,box,trace⟩ := hx
  rw [← e] at hz
  obtain ⟨_,sp⟩ := g.tray
  obtain ⟨i,hi⟩ := m.mem_roots.mp (sp.mem j)
  refine ⟨i, 1, ?_⟩
  let := (l.setting Unit).action
  rw [MulOpposite.op_one,one_smul,inv_one,one_smul]
  refine ⟨?_,?_⟩
  · change Day.label z ∈ m.r.labels (m.y i)
    rw [hi]
    exact m.r.print_subset j (trace_print _ _ (show z.label ∈ _ from hz.label.symm ▸ trace))
  · suffices LinkBox ((C • w) ()) (z.string false) (radio (m.y i)) from
      ⟨fun _ => this.lat,fun _ => this.aux⟩
    rw [hi]
    exact LinkBox.trans
      (LinkBox.mono (hz.sync false) (fun i => (rate_le slow cp i).trans cl)) box

end Radial
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
