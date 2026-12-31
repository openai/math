module

public import OAI.NumberTheory.Langlands.AF.LocalExact
public import OAI.NumberTheory.Langlands.BF.BFLoc
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.BLSum
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-! Local passage on bounded maps and bounded lattices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF.LocalExact
open scoped Ac
open BF BL

variable {C D : Ac} [Abel C] [Tau C] [Abel D] [Tau D] {F : AF C D}
variable (h : F.LocalExact) {A B R : FB C}

theorem inverts : (h.fb.seq (bd D)).Inverts Denom := by
  intro X Y f hf
  cases hf
  change ((bd D).map (h.fb.map _)).IsIso
  rw [fb_tau,map_seq,bd_tau]
  exact ((bd D).map_isIso (IsoA.hom_isIso _)).seq (tau_isIso _ _)

/-- Apply passage on bounded formal morphisms. -/
@[instance_reducible] def bf : AF (BF C) (BF D) :=
  (loc C).desc _ h.inverts

/-- Typed alias. -/
abbrev bmap (f : Mor (bd C A) (bd C B)) :
    Mor (bd D (h.fb A)) (bd D (h.fb B)) :=
  h.bf.map f

/-- Typed alias. -/
abbrev biso (e : IsoA (bd C A) (bd C B)) :
    IsoA (bd D (h.fb A)) (bd D (h.fb B)) :=
  h.bf.iso e

theorem bmap_aid (A : FB C) : h.bmap (aid (bd C A)) = aid _ :=
  h.bf.map_aid _

theorem bmap_seq (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C R)) :
    h.bmap (f ≫ₐ g) = h.bmap f ≫ₐ h.bmap g :=
  h.bf.map_seq ..

theorem bmap_bd (f : Mor A B) : h.bmap ((bd C).map f) = (bd D).map (h.fb.map f) :=
  (loc C).desc_map ..

@[simp] theorem biso_hom (e : IsoA (bd C A) (bd C B)) :
    (h.biso e).hom = h.bmap e.hom := rfl

@[simp] theorem biso_inv (e : IsoA (bd C A) (bd C B)) :
    (h.biso e).inv = h.bmap e.inv := rfl

/-- Passage of bounded lattices. -/
def bl (L : BL A) : BL (h.fb A) :=
  act (h.biso L.chart) (base _)

variable {f : Mor (bd C A) (bd C B)} {L : BL A} {M : BL B}

theorem sends_base (hf : Sends f (base _) (base _)) :
    Sends (h.bmap f) (base _) (base _) := by
  obtain ⟨g,rfl⟩ := sends_base_iff.mp hf
  rw [bmap_bd]
  exact sends_bd _

theorem sends (hf : Sends f L M) : Sends (h.bmap f) (h.bl L) (h.bl M) := by
  rw [bl, bl, sends_act_dom, sends_act_cod, biso_hom, biso_inv, ← bmap_seq, ← bmap_seq]
  apply sends_base
  rwa [← sends_act_cod, ← sends_act_dom, chart_act, chart_act]

theorem mono : Monotone (h.bl (A := A)) := by
  intro L M k
  rw [← sends_aid, ← bmap_aid]
  exact h.sends (sends_aid.mpr k)

theorem bl_act (e : IsoA (bd C A) (bd C B)) (L : BL A) :
    h.bl (act e L) = act (h.biso e) (h.bl L) :=
  ((act_eq _).mpr ⟨h.sends (sends_act _ _),h.sends (sends_act_inv _ _)⟩).symm

@[simp] theorem bl_base (A : FB C) : h.bl (base A) = base _ := by
  rw [bl,act_eq,biso_hom,biso_inv]
  have k := (base A).chart_act
  rw [act_eq] at k
  exact ⟨h.sends_base k.1,h.sends_base k.2⟩

theorem bl_move_nonpos (L : BL A) {t : ℝ} (ht : 0 ≤ t) :
    h.bl (L.move (-t)) = (h.bl L).move (-t) := by
  suffices ∀ A : FB C, h.bl ((base A).move (-t)) = (h.bl (base A)).move (-t) by
    obtain ⟨R,e,rfl⟩ := L.exists_chart
    rw [← act_move, bl_act, bl_act, this, act_move]
  intro R
  have e : h.biso (tauIso t (bd C R)) =
      ((bd D).iso ((h.fbUnit t).app R)).trans (tauIso t _) := by
    apply IsoA.ext
    rw [biso_hom,tauIso_hom ht,← bd_tau,bmap_bd,fb_tau,map_seq,bd_tau,
      IsoA.trans_hom,tauIso_hom ht]
    rfl
  rw [← act_tauIso,bl_act,e,act_trans,bl_base,act_bd_base,act_tauIso]

theorem bl_move (L : BL A) (t : ℝ) : h.bl (L.move t) = (h.bl L).move t := by
  rcases le_total 0 t with ht|ht
  · have k := h.bl_move_nonpos (L.move t) ht
    simpa using congrArg (fun M ↦ M.move t) k.symm
  · simpa using h.bl_move_nonpos L (neg_nonneg.mpr ht)

theorem bound {t : ℝ} (hf : Bound f t) : Bound (h.bmap f) t := by
  rw [bound_iff] at hf ⊢
  simpa [bl_move] using h.sends hf

omit h in
private theorem act_range (a : IsoA (bd C A) (bd C B)) (u : Mor A B)
    (k : (bd C).map u = a.hom) {d : ℝ} (hd : 0 ≤ d)
    (low : (base _).move (-d) ≤ act a (base _)) :
    ofSb ((win d).map u).range = act a (base _) := by
  rw [ofSb_range hd,k]
  apply eq_of_forall_ge_iff
  intro _
  rw [push_le, ← act_le]
  exact ⟨fun s ↦ s.1, fun s ↦ ⟨s,low.trans s⟩⟩

theorem bl_ofSb {d : ℝ} (hd : 0 ≤ d) (S : Sb (win d A)) :
    h.bl (ofSb S) = ofSb (A := h.fb A) (d := d) (F.sub S) := by
  obtain ⟨B,a,ha⟩ := (ofSb S).exists_chart
  have hu : act a (base _) ≤ base _ := ha.trans_le (ofSb_le _)
  have hl : (base _).move (-d) ≤ act a (base _) := (le_ofSb hd _).trans_eq ha.symm
  rw [act_le,sends_base_iff] at hu
  obtain ⟨u,k⟩ := hu
  have e : S = ((win d).map u).range :=
    le_antisymm ((baseLayer A d).lift_le_lift.mp
      ((act_range a u k hd hl).trans ha).ge)
      ((baseLayer A d).lift_le_lift.mp ((act_range a u k hd hl).trans ha).le)
  rw [← ha, bl_act, bl_base, e, h.exact.sub_range]
  refine (act_range (h.biso a) (h.fb.map u) ?_ hd ?_).symm
  · rw [biso_hom,← k,bmap_bd]
  · simpa [bl_move,bl_act] using h.mono hl

theorem bl_push (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    h.bl (push f L M) = push (h.bmap f) (h.bl L) (h.bl M) := by
  obtain ⟨A',B',a,b,u,d,hd,rfl,rfl,k⟩ := exists_push_chart f L M
  rw [bl_act,bl_act,push_act_cod,push_act_dom,← k, ← ofSb_range hd,
    bl_act, bl_ofSb _ hd, h.exact.sub_range, push_act_cod,push_act_dom,
    biso_hom,biso_inv,← bmap_seq,← bmap_seq,← k,bmap_bd,bl_move,bl_base,bl_base,
    ← ofSb_range hd]
  rfl

omit h in
private theorem pull_chart {A' B' : FB C} (f : Mor (bd C A) (bd C B))
    (a : IsoA (bd C A') (bd C A)) (b : IsoA (bd C B') (bd C B))
    (L : BL A') (M : BL B') :
    pull f (act a L) (act b M) = act a (pull (a.hom ≫ₐ f ≫ₐ b.inv) L M) :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [le_pull,le_act,sends_act_cod,le_act,sends_to_pull]
    simp

omit h in
theorem _root_.OAI.NumberTheory.Langlands.BL.ofSb_bot (A : FB C) {d : ℝ} (hd : 0 ≤ d) :
    ofSb (⊥ : Sb (win d A)) = (base A).move (-d) := by
  refine le_antisymm ?_ (le_ofSb hd _)
  rw [← (baseLayer A d).lift_sb (floor_le _ hd) inf_le_right]
  exact (baseLayer A d).lift_le_lift.mpr bot_le

theorem bl_pull (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    h.bl (pull f L M) = pull (h.bmap f) (h.bl L) (h.bl M) := by
  obtain ⟨A',B',a,b,u,d,hd,rfl,rfl,k⟩ := exists_push_chart f L M
  rw [bl_act,bl_act,bl_move,bl_base,bl_base,pull_chart,pull_chart,
    biso_hom,biso_inv,← bmap_seq,← bmap_seq,← k,bmap_bd,
    ← ofSb_bot B' hd, ← ofSb_bot (h.fb _) hd, ← ofSb_pull, ← ofSb_pull,
    bl_act, bl_ofSb _ hd, h.exact.sub_pull, AF.sub_bot]
  rfl

theorem bl_sup (L M : BL A) : h.bl (L ⊔ M) = h.bl L ⊔ h.bl M := by
  rw [← push_aid, bl_push,bmap_aid,push_aid]

theorem bl_inf (L M : BL A) : h.bl (L ⊓ M) = h.bl L ⊓ h.bl M := by
  rw [show L ⊓ M = pull (aid _) L M from
      eq_of_forall_le_iff fun _ ↦ by rw [le_inf_iff,le_pull,sends_aid],
    bl_pull,bmap_aid]
  exact eq_of_forall_le_iff fun _ ↦ by rw [le_inf_iff,le_pull,sends_aid]

theorem bGap_bl {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length D G)
    (L M : BL A) : ℓ.bGap (h.bl L) (h.bl M) = (ℓ.precomp h.exact).bGap L M := by
  obtain ⟨A',B',a,b,u,d,hd,rfl,rfl,k⟩ := exists_push_chart (aid _) L M
  rw [bl_act,bl_act,bl_move,bl_base,bl_base]
  rw [← (ℓ.precomp h.exact).bGap_sup, ← ℓ.bGap_sup, ← push_aid, ← push_aid,
    (ℓ.precomp h.exact).bGap_push_chart a b hd rfl rfl k,
    ℓ.bGap_push_chart _ _ hd rfl rfl (u := h.fb.map u),
    Length.precomp_rk]
  · rfl
  rw [biso_hom,biso_inv,← h.bmap_aid A,← bmap_seq,← bmap_seq,← k,bmap_bd]

def bipIso (A B : FB C) :
    IsoA (bd D (h.fb (bip A B))) (bd D (bip (h.fb A) (h.fb B))) :=
  (bd D).iso (h.fb.bipIso A B)

theorem bl_sum (L : BL A) (M : BL B) :
    act (h.bipIso A B) (h.bl (L.sum M)) = (h.bl L).sum (h.bl M) := by
  rw [act_eq,sends_to_sum,sends_from_sum]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change Sends ((bd D).map _ ≫ₐ (bd D).map bip.fst) _ _
    rw [← map_seq,bipIso_hom_fst,← bmap_bd]
    exact h.sends (sends_fst _ _)
  · change Sends ((bd D).map _ ≫ₐ (bd D).map bip.snd) _ _
    rw [← map_seq,bipIso_hom_snd,← bmap_bd]
    exact h.sends (sends_snd _ _)
  · change Sends ((bd D).map (@bip.inl (FB D) (h.fb A) (h.fb B)) ≫ₐ (bd D).map _) _ _
    rw [← map_seq,bipIso_inl_inv,← bmap_bd]
    exact h.sends (sends_inl _ _)
  · change Sends ((bd D).map (@bip.inr (FB D) (h.fb A) (h.fb B)) ≫ₐ (bd D).map _) _ _
    rw [← map_seq,bipIso_inr_inv,← bmap_bd]
    exact h.sends (sends_inr _ _)

end OAI.NumberTheory.Langlands.AF.LocalExact
