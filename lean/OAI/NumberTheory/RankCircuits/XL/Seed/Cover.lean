module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Flight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {i : K →+* L} {Q : Subgroup (Deck L)} {S : Finset Nat.Primes}

/-- A Galois covering. -/
structure Cover (i : K →+* L) (Q : Subgroup (Deck L)) : Prop where
  fix : ∀ g ∈ Q, ∀ x, g (i x) = i x
  trans {a b : Emb L} : a.comp i = b.comp i → ∃ g ∈ Q, rig g a = b

namespace Cover

variable (h : Cover i Q)
include h

omit [NumberField K] in
lemma rig_comp {g} (hg : g ∈ Q) (a : Emb L) : (rig g a).comp i = a.comp i :=
  Emb.ext fun x ↦ by rw [Emb.comp_apply,rig_apply,h.fix _ (Q.inv_mem hg)]; rfl

lemma ports_below {g} (hg : g ∈ Q) :
    ∀ w, (ports g w).below i = w.below i :=
  every_post fun _ _ ↦ by rw [ports_post,below_post,below_post,h.rig_comp hg]

lemma fiber_card (a : Emb K) : Set.ncard {b : Emb L | b.comp i = a} = Nat.card Q := by
  obtain ⟨a,rfl⟩ := a.extend i
  change _ = Nat.card (Q : Set (Deck L))
  rw [Nat.card_coe_set_eq]
  symm
  apply Set.BijOn.ncard_eq (f := fun g ↦ rig g a)
  exact ⟨fun _ hg ↦ h.rig_comp hg a,(rig_inj a).injOn, fun _ e ↦ h.trans (Eq.symm e)⟩

lemma ports_trans {w w' : V L} (e : w.below i = w'.below i) :
    ∃ g ∈ Q, ports g w = w' := by
  obtain ⟨p,hw⟩ : ∃ p, w.p = p := ⟨_,rfl⟩
  have hw' : w'.p = p := by simpa [hw] using congrArg V.p e.symm
  obtain ⟨a,rfl⟩ := send hw
  obtain ⟨b,rfl⟩ := send hw'
  rw [below_post,below_post,(post_spec p).fiber] at e
  obtain ⟨τ,e⟩ := e
  rw [← Emb.smul_comp] at e
  obtain ⟨g,hg,rfl⟩ := h.trans e
  exact ⟨g,hg, by rw [ports_post,rig_smul,post_loc]⟩

lemma fly_fixed (J : Track K S) : fly i J ∈ tracks.fixed Q :=
  fun g hg ↦ Subtype.ext (Finsupp.ext fun w ↦ by
    simp [tracks_apply,fly_val,hoist_apply,h.ports_below (Q.inv_mem hg)])

lemma descend (I : Track L S) (hI : I ∈ tracks.fixed Q) :
    ∃ J, fly i J = I := by
  choose s E using below_surj i
  let J : D K := Finsupp.ofSupportFinite (fun v ↦ I.val (s v))
    ((I.val.support.image (fun w ↦ w.below i)).finite_toSet.subset fun v hv ↦
      Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr hv,E v⟩)
  have e : hoist i J = I.val := Finsupp.ext fun w ↦ by
    obtain ⟨g,hg,eg⟩ := h.ports_trans (E (w.below i))
    change I.val (s (w.below i)) = _
    rw [(ports.eq ..).mp eg,← tracks_apply,hI g hg]
  exact ⟨⟨J,(hoist_away i _).mp (e.symm ▸ I.prop)⟩,Subtype.ext e⟩

end Cover

lemma ports_f (g : Deck K) : ∀ v, (ports g v).f = v.f :=
  every_post fun p a ↦ by
    apply mul_left_cancel₀ (post p a).e_pos.ne'
    nth_rw 1 [← ports_e g]
    rw [← (post_spec p).count _ (by simp),← (post_spec p).count _ (post_p ..)]
    symm
    apply Set.BijOn.ncard_eq (f := rig g)
    refine ⟨fun b e ↦ ?_, (rig.injective g).injOn, fun b e ↦ ?_⟩
    · exact (ports_post ..).symm.trans (congrArg (ports g) e)
    · refine ⟨rig g⁻¹ b,?_,rig.act_inv ..⟩
      exact (ports_post ..).symm.trans ((ports.eq ..).mp (Eq.symm e)).symm

def Split (i : K →+* L) (v : V K) : Prop :=
  ∃ w : V L, w.below i = v ∧ w.f = v.f

variable {p : Nat.Primes}

lemma Glassy.f_dvd (g : Glassy L p) (i : K →+* L) (w : V L) (hp : w.p = p) :
    (w.below i).f ∣ w.f := by
  obtain ⟨a,rfl⟩ := send hp
  rw [below_post, ← (g.below i).period, ← Emb.smul_comp, g.fixes]

lemma Glassy.zperiod (g : Glassy K p) (a : Emb K) (n : ℤ) :
    fr p ^ n • a = a ↔ ((post p a).f : ℤ) ∣ n := by
  cases n with
  | ofNat n =>
    change _ ^ (n : ℤ) • a = _ ↔ _ ∣ (n : ℤ)
    rw [zpow_natCast,g.period,Int.natCast_dvd_natCast]
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, dvd_neg,zpow_neg,zpow_natCast,inv_smul_eq_iff,eq_comm,g.period,
      Int.natCast_dvd_natCast]

namespace Cover

variable (h : Cover i Q)
include h

lemma above_split (w : V L) :
    Split i (w.below i) ↔ w.f = (w.below i).f := by
  refine ⟨?_,fun e ↦ ⟨w,rfl,e⟩⟩
  rintro ⟨v,e,f⟩
  obtain ⟨g,_,rfl⟩ := h.ports_trans e
  exact (ports_f ..).trans f

lemma split_post (g : Glassy L p) (a : Emb L) :
    Split i (post p (a.comp i)) ↔
      fr p ^ (post p (a.comp i)).f • a = a := by
  rw [← below_post,h.above_split,g.period]
  exact ⟨fun e ↦ dvd_of_eq e,fun d ↦ Nat.dvd_antisymm d (g.f_dvd _ _ (post_p ..))⟩

lemma free (g : Glassy L p) (w : V L) (hp : w.p = p)
    (s : Split i (w.below i)) : ports.Free Q w := by
  obtain ⟨a,rfl⟩ := send hp
  intro τ ht ft
  apply rig_inj a
  beta_reduce
  rw [rig.one]
  obtain ⟨z,e⟩ := (g.fiber ..).mp (ft.symm.trans (ports_post ..))
  rw [← e,g.zperiod,(h.above_split _).mp s,below_post, ← (g.below i).zperiod,
    ← Emb.smul_comp, e, h.rig_comp ht]

lemma hoist_split [Fintype Q] (g : Glassy L p) (w : V L) (hp : w.p = p)
    (s : Split i (w.below i)) :
    hoist i (w.below i).atom = ∑ τ : Q, (ports τ.val w).atom := by
  ext v
  rw [hoist_apply,V.atom_apply,Finsupp.finsetSum_apply]
  split
  next e =>
    obtain ⟨τ,ht,rfl⟩ := h.ports_trans e
    rw [Finset.sum_eq_single (⟨τ,ht⟩ : Q), V.atom_apply,ite_eq_left rfl]
    · intro σ _ ne
      rw [V.atom_apply,ite_eq_right]
      exact fun e ↦ ne ((h.free g w hp s).injective ports e)
    · simp
  next e =>
    symm
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [V.atom_apply,ite_eq_right]
    rintro rfl
    exact e (h.ports_below τ.prop w).symm

lemma fly_split (S : Finset Nat.Primes) (g : Glassy L p)
    (w : V L) (hp : w.p = p) (s : Split i (w.below i)) :
    fly i (lay S (w.below i).atom) = tracks.sweep Q (lay S w.atom) := by
  let := Fintype.ofFinite Q
  rw [fly_lay,h.hoist_split g w hp s,map_sum,Dance.sweep_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (tracks_atom ..).symm

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
