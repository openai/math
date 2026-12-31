module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Bullet
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Quoted tenders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

namespace Bullet
variable {b : I → Bullet B} {x : Stock b l y}
variable {A : Badges} {z : I → Badge → ℕ} {f : Face} {r : ℝ}

lemma rects_mono {a : Bullet B} {x : a.Lot l y} (h : x.Sound)
    {w} : Monotone (a.rects x w) :=
  fun _ _ hn => Set.image_mono fun _ hp => h.allows_mono hp Finset.Subset.rfl hn

lemma inbox_eq (i : I) (n : ℕ) :
    (cap b x A z).inbox (Shed.tier x z A) i n =
      (b i).rects (x i) (A.withZoom (z i)) n := by
  unfold rects
  rw [Badges.forget_withZoom]
  rfl

open Query

-- Proof parallel to Terrain.pass_iff
lemma pass_iff (s : ∀ i, (x i).Sound) (h : Volume b x A U r)
    (p : stockBid b A z S) :
    Tender.Pass (purse b x) U A z p ↔
      Shed.Auth B.gears x z A U r (fun i => (b i).map (p i)) := by
  simp only [Tender.Pass, Pass, purse, ticket, Tender.lot, Badges.forget_withZoom]
  unfold Volume at h
  unfold Shed.Auth Capsule.Award
  rw [funext (Shed.cap_mass B.gears x z A), funext (Shed.cap_unit B.gears x z A),
     funext (fun i => funext (inbox_eq (x := x) (z := z) (A := A) i))]
  refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · intro ε he
    obtain ⟨m,-,hm⟩ := exists_toll_lt he 0
    have l : r < r + ε - toll m := by linarith
    filter_upwards [p m,h.eventually (gt_mem_nhds l)] with i pi hi
    exact pi.1.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp hi.le) (Terrain.unit_pos ..).le)
  · intro n ε he
    obtain ⟨m,mn,hm⟩ := exists_toll_lt he n
    filter_upwards [p m] with i pi p hp
    exact (pi.2 p (rects_mono (s i) mn hp)).trans
      (mul_le_mul_of_nonneg_right hm.le (Sigils.mass_pos _).le)
  · intro p n
    have l : r + toll n / 2 - toll n < r := by
      linarith [toll_pos n]
    filter_upwards [p.fits _ (half_pos (toll_pos n)),h.eventually (lt_mem_nhds l),
      p.hits n _ (toll_pos n)] with i pi hi qi
    exact ⟨pi.trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp hi.le)
      (Terrain.unit_pos ..).le), qi⟩

omit [GenericKit] in
lemma ci_of_rate (h : Tender.Rate U f A z) : U.CI := by
  have : A.slots.Nonempty := Finset.card_pos.mp (by rw [h.single]; decide)
  obtain ⟨_,hx⟩ := this
  obtain ⟨a,ha,_⟩ := Finset.mem_image.mp hx
  exact ⟨_, tendsto_nat_floor_atTop.comp (h.flight.big _ ha)⟩

lemma exists_auth [U.CI]
    (s : ∀ i, (b i).Visible (x i))
    (v : (cap b x A z).Valid U)
    (g : (cap b x A z).Paid U (Shed.tier x z A) r) :
    ∃ p : stockBid b A z S, Shed.Auth B.gears x z A U r (fun i => (b i).map (p i)) := by
  let C := cap b x A z
  let M (i : I) : Set (C.Cuts i) := Set.range ((b i).map (S := S) (w := A.withZoom (z i)))
  have rays (i) : Monotone (C.inbox (Shed.tier x z A) i) := by
    rw [show C.inbox _ i = _ from
      funext (inbox_eq (x := x) (z := z) (A := A) i)]
    exact rects_mono (s i).toSound
  have nest (i) (n) : C.inbox (Shed.tier x z A) i n ⊆ M i := by
    rw [inbox_eq]
    rintro _ ⟨p,_,rfl⟩
    exact (s i).seen _ p

  obtain ⟨k,hk⟩ := v.mass_le
  obtain ⟨i,hi⟩ := hk.exists
  have kp : 0 < k := pos_of_mul_pos_left ((C.mass_pos i).trans_le hi) (C.unit_pos i).le
  obtain ⟨L,vL,hL⟩ := g.upper.exists_valid_in (.of_forall rays)
    (.of_forall C.mass_pos) (.of_forall C.unit_pos) ⟨k,kp,hk⟩
    (.of_forall fun _ => rk_nonneg _) M
    (fun i => ⟨⊥,(b i).showIn.app_bot⟩)
    (by
      apply Eventually.of_forall
      rintro i _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
      exact ⟨_,(b i).showIn.app_sup p q⟩)
    (by
      intro n ε he
      exact ⟨n, ε, he, fun η hη => .of_forall fun i =>
        ⟨_, .rfl, fun _ => id,
          fun p hp => ⟨p, nest i n hp, by
            simpa using mul_nonneg hη.le (C.mass_pos i).le⟩⟩⟩)
  choose p hp using hL
  have e : (fun i => (b i).map (p i)) = L := funext hp
  refine ⟨p, ?_⟩
  rw [e]
  exact vL

lemma rich
    (s : ∀ i, (b i).Visible (x i))
    (h : ∀ A z, Tender.Rate U f A z → ∃ r, Volume b x A U r ∧
      (cap b x A z).Valid U ∧ (cap b x A z).Paid U (Shed.tier x z A) r) :
    Tender.Rich (purse b x) U f := by
  intro A z hrate
  have := ci_of_rate hrate
  obtain ⟨r,hr,v,g⟩ := h A z hrate
  obtain ⟨p,hp⟩ := exists_auth s v g
  exact ⟨p, (pass_iff (fun i => (s i).toSound) hr p).mpr hp⟩

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place.Funds.rich (h : Funds b x U f) : Tender.Rich (purse b x) U f := by
  apply Bullet.rich h.visible
  intro A z hz
  obtain ⟨r,v⟩ := h.solvent A z hz
  exact ⟨r,v.volume,v.sky.valid,v.sky.paid⟩

end Bullet
end OAI.NumberTheory.Langlands.LatticeModifications.Place
