module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Bright
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Dwell
import OAI.NumberTheory.Langlands.RotorRank

public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.SemiAct.ProofTint.RotorTint
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Pinch
public import OAI.NumberTheory.Langlands.TokensStack
import Mathlib.Tactic.Abel
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Maximality in all homogeneous polynomial tests

Higman linearization keeping the grading. Induct on number of
product nodes; eliminate one by enlarging a block.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
namespace SpinFresh

variable {C N : Ac} [Tensor N]

variable (S : SemiAct C N) {X Z R : Tone C} {Y : N}

open SemiAct SemiAct.ProofTint

inductive Cost (S : SemiAct C N) (Y : N) :
    (X Z : Tone C) → Family S Y X.obj Z.obj → ℕ → Prop
| affine {X Z : Tone C} {a f}
    (ha : Even X Z a) (hf : Step S X Z (Y := Y) f) :
    Cost S Y X Z (B S a f) 0
| times {X Z R : Tone C} {F G H i j k}
    (hF : Cost S Y X Z F i) (hG : Cost S Y X R G j) (hH : Cost S Y R Z H k) :
    Cost S Y X Z (fun v => F v + G v ≫ₐ H v) (i+j+k+1)

@[local simp] theorem zero_act (A D : C) (E) :
    S.map (0 : Mor A D) (aid E) = 0 := (S.right E).map_zero _ _

theorem neg_act {A D : C} (f : Mor A D) (E) :
    S.map (-f) (aid E) = - S.map f (aid E) := (S.right E).map_neg _

variable {S}

theorem Even.zero (X Z : Tone C) : Even X Z 0 := by intro n hn; simp
theorem Step.zero (S : SemiAct C N) (Y) (X Z : Tone C) :
    Step S X Z (Y := Y) 0 := by intro n hn; simp
theorem Even.id (X : Tone C) : Even X X (aid _) := by intro n hn; simp

namespace Cost

theorem const (S : SemiAct C N) (Y) {a} (ha : Even X Z a) :
    Cost S Y X Z (fun v => S.map a (aid v.carrier)) 0 := by
  convert Cost.affine ha (Step.zero S Y X Z) using 1
  funext v; simp [B, SemiAct.insert]

theorem zero (S : SemiAct C N) (Y X Z) : Cost S Y X Z (fun _ => 0) 0 := by
  simpa using const S Y (Even.zero X Z)

theorem plus_aff {F i} (h : Cost S Y X Z F i)
    {a f} (ha : Even X Z a) (hf : Step S X Z (Y := Y) f) :
    Cost S Y X Z (fun v => B S a f v + F v) i := by
  induction h with
  | @affine X Z b g hb hg =>
    have hc : Even X Z (a+b) := by intro n hn; rw [Mor.add_seq,Mor.seq_add,ha,hb]
    have hk : Step S X Z (f+g) := by intro n hn; rw [Mor.add_seq,Mor.seq_add,hf,hg,nsmul_add]
    convert Cost.affine hc hk using 1
    funext v
    simp only [B, SemiAct.insert, BiAF.add_map, Mor.seq_add]
    exact add_add_add_comm ..
  | times _ hG hH ih =>
    simpa only [add_assoc] using Cost.times (ih ha hf) hG hH

theorem plus {F G i j} (h : Cost S Y X Z F i) (k : Cost S Y X Z G j) :
    Cost S Y X Z (fun v => F v + G v) (i+j) := by
  induction h with
  | affine ha hf => simpa only [zero_add] using k.plus_aff ha hf
  | times _ hG hH ih =>
    convert Cost.times (ih k) hG hH using 1
    · funext v
      exact add_right_comm ..
    · omega

theorem frame {F i} (h : Cost S Y X Z F i)
    {P Q : Tone C} {p q} (hp : Even P X p) (hq : Even Z Q q) :
    Cost S Y P Q
      (fun v => S.map p (aid v.carrier) ≫ₐ F v ≫ₐ S.map q (aid v.carrier)) i := by
  induction h generalizing P Q with
  | @affine X Z a f ha hf =>
    have hb : Even P Q (p ≫ₐ a ≫ₐ q) := by
      intro n hn
      rw [Mor.seq_assoc,Mor.seq_assoc,hq,raₐ% ha,raₐ% hp]
    have hg : Step S P Q (S.map p (aid Y) ≫ₐ f ≫ₐ q) := by
      intro n hn
      rw [Mor.seq_assoc,Mor.seq_assoc,hq]
      have e := hf n hn
      rw [raₐ% e,ns_seq,Mor.seq_assoc,seq_ns,← raₐ% S.iwr_seq,hp,raₐ% S.iwr_seq]
    convert Cost.affine hb hg using 1
    funext v
    rw [B,B,insert_comp,Mor.add_seq,Mor.seq_add,iwr_seq,iwr_seq]
  | @times X Z R _ _ _ _ _ _ _ _ _ ih jh kh =>
    convert Cost.times (ih hp hq) (jh hp (Even.id R)) (kh (Even.id R) hq) using 1
    funext v
    simp [Mor.add_seq,Mor.seq_add]
end Cost

theorem witness {F} (t : Test S Y X Z F) : ∃ i, Cost S Y X Z F i := by
  induction t with
  | const ha => exact ⟨_,Cost.const _ _ ha⟩
  | lin hf =>
    use 0
    convert Cost.affine (Even.zero _ _) hf using 1
    funext v; simp [B]
  | add _ _ ih jh => exact ⟨_, ih.choose_spec.plus jh.choose_spec⟩
  | seq _ _ ih jh =>
    have t := Cost.times (Cost.zero ..) ih.choose_spec jh.choose_spec
    simp only [zero_add] at t
    exact ⟨_, t⟩

public abbrev bundle (X Z : Tone C) : Tone C :=
  ⟨bip X.obj Z.obj, fun n h => bip.iso (X.dil n h) (Z.dil n h)⟩

open bip in
public lemma bundle_fst (X R : Tone C) : Even (bundle X R) X fst := by intro n hn; simp [bundle,iso]

open bip in
public lemma bundle_snd (X R : Tone C) : Even (bundle X R) R snd := by intro n hn; simp [bundle,iso]

open bip in
public lemma bundle_inl (Z R : Tone C) : Even Z (bundle Z R) inl := by intro n hn; simp [bundle,iso]

open bip in
public lemma bundle_inr (Z R : Tone C) : Even R (bundle Z R) inr := by intro n hn; simp [bundle,iso]

open bip in
def board (S : SemiAct C N) {A D P : C} (F : Family S Y A D)
    (G : Family S Y A P) (H : Family S Y P D) :
    Family S Y (bip A P) (bip D P) :=
  fun v =>
    S.map fst (aid _) ≫ₐ F v ≫ₐ S.map inl (aid _) +
    S.map fst (aid _) ≫ₐ G v ≫ₐ S.map inr (aid _) +
    S.map snd (aid _) ≫ₐ H v ≫ₐ S.map inl (aid _) +
    S.map (-(snd ≫ₐ inr)) (aid _)

open bip in
theorem Cost.boarded {F G H i j k}
    (hF : Cost S Y X Z F i) (hG : Cost S Y X R G j) (hH : Cost S Y R Z H k) :
    Cost S Y (bundle X R) (bundle Z R) (board S F G H) (i+j+k) := by
  have p := bundle_fst X R
  have q := bundle_snd X R
  have l := bundle_inl Z R
  have r := bundle_inr Z R
  have s : Even (bundle X R) (bundle Z R) (-(snd ≫ₐ inr)) := by
    intro n hn
    rw [Mor.neg_seq,Mor.seq_neg,Mor.seq_assoc,r,raₐ% q]
  exact (((hF.frame p l).plus (hG.frame p r)).plus (hH.frame q l)).plus
    (Cost.const _ _ s)

open bip in
theorem flip_iso {A D P : C} {p : Mor D A} {q : Mor D P}
    (hq : (lift p q).IsIso) (f : Mor A P) :
    (lift p (p ≫ₐ f - q)).IsIso := by
  let t : Mor (bip A P) _ := lift fst (fst ≫ₐ f - snd)
  have a : t ≫ₐ t = aid _ := by
    apply ext_in <;> simp [t,Mor.seq_sub]
  have b : lift p q ≫ₐ t = lift p (p ≫ₐ f - q) := by
    apply ext_in <;> simp [t,Mor.seq_sub]
  rw [← b]
  exact hq.seq (IsoA.hom_isIso ⟨t,t,a,a⟩)

variable {P : N}

/-- For example, invoke any slot of a stack via the corresponding
projection. -/
public theorem pull_test {F} (t : Test S Y X Z F) (p : Mor P Y) :
    Test S P X Z (fun v => F (v.post p)) := by
  induction t with
  | const h => exact Test.const h
  | add _ _ ih jh => exact ih.add jh
  | seq _ _ ih jh => exact ih.seq jh
  | @lin X Z f hf =>
    have g : Step S X Z (S.map (aid X.obj) p ≫ₐ f) := by
      intro n hn
      rw [Mor.seq_assoc,hf,seq_ns,raₐ% iwr_slide]
    convert Test.lin g using 1
    funext v
    exact Methods.Context.pre_insert (S := S) ⟨_,_,0,f⟩ _ _

variable [Abel C]

public theorem Spins.post {ℓ r} {v : Spigot Y} (h : Spins S r ℓ v)
    {p : Mor Y P} (hp : ∃ i, i ≫ₐ p = aid _) :
    Spins S r ℓ (v.post p) where
  rank := h.rank
  top := by
    intro X Z F t u hu
    obtain ⟨i,e⟩ := hp
    rw [← Spigot.post_aid u,← e,← Spigot.post_post]
    exact h.top (pull_test t p) (u.post i) hu

open bip in
theorem schur (ℓ : Length C ℝ) {A D P : C}
    (F : Family S Y A D) (G : Family S Y A P) (H : Family S Y P D)
    (v : Spigot Y) :
    ℓ.rk (board S F G H v) = ℓ (S P v.carrier) + ℓ.rk (F v + G v ≫ₐ H v) := by
  let E := v.carrier
  have iso (X : C) : (lift (S.map (fst : Mor (bip X P) _) (aid E))
      (S.map snd (aid E))).IsIso :=
    ((S.right E).bipIso ..).hom_isIso
  let q := S.map (fst : Mor (bip A P) _) (aid E) ≫ₐ G v - S.map snd (aid E)
  have r : board S F G H v ≫ₐ S.map snd (aid E) = q ≫ₐ aid _ := by
    simp [board,q,Mor.add_seq,Mor.neg_seq,neg_act,← iwr_seq,sub_eq_add_neg,E]
  have l : board S F G H v ≫ₐ S.map fst (aid E) =
      S.map fst (aid E) ≫ₐ (F v + G v ≫ₐ H v) + q ≫ₐ (- H v) := by

    simp [board,q,Mor.add_seq,Mor.neg_seq,neg_act,← iwr_seq,sub_eq_add_neg,E,
      Mor.seq_add,Mor.seq_neg]
    abel
  rw [(ℓ.triangular _ _ _ _ (flip_iso (iso A) _) (iso D) l r).2]
  rw [ℓ.rk_aid,Mor.ker_aid,Mor.push_bot,sup_bot_eq]
  rfl

variable [QLinear C] {r} {ℓ} (spec : S.RotorSpec r ℓ)
include spec

theorem result {v u : Spigot Y} (m : Match r v u)
    {F i} (t : Cost S Y X Z F i) :
    ℓ.rk (F u) ≤ ℓ.rk (F v) := by
  induction i generalizing X Z with
  | zero =>
    cases t with
    | affine ha hf => exact m.affine spec ha hf
  | succ n ih =>
    cases t with
    | times t b c =>
      have low := ih (t.boarded b c)
      obtain ⟨hv,hu⟩ := m.ranks spec.rank
      rwa [schur,schur,spec.len,spec.len,hu,hv,add_le_add_iff_left] at low

/-- Maximum in any homogeneous test involving the entire stack.
In particular total-degree tests with arbitrarily many slots for
the same multiplier, each on a separate battery: the parameter
is the direct sum of slots with their `stack` multiplier. -/
public theorem Match.best {v u : Spigot Y} (m : Match r v u)
    {F} (t : Test S Y X Z F) :
    ℓ.rk (F u) ≤ ℓ.rk (F v) :=
  result spec m (witness t).choose_spec

public theorem spins_rotor {v : Spigot Y} (hv : v.Rotor r) :
    Spins S r ℓ v where
  rank := hv.rank
  top t _ hu := Match.best spec (.rotor hv hu) t

end SpinFresh

namespace SpinFresh
open scoped Ac

variable {C N : Ac} [QLinear C] [Tensor N]

/-- Integral grading on vertices. Shift all degrees in a diagram
to be nonnegative. -/
@[expose] public def pitch (X : C) (d : ℕ) : Tone C :=
  ⟨X, fun n h => (QLinear.isIso_nsmul_aid X (n^d) (Nat.pow_pos h)).iso⟩

public lemma pitch_even {X Z : C} (d) (a : Mor X Z) :
    Even (pitch X d) (pitch Z d) a := by
  intro n _
  change a ≫ₐ ((n^d) • aid _) = ((n^d) • aid _) ≫ₐ a
  rw [seq_ns,ns_seq,Mor.seq_aid,Mor.aid_seq]

public lemma pitch_step (S : SemiAct C N) {X Z : C} {Y} (d) (f : Mor (S X Y) Z) :
    Step S (pitch X d) (pitch Z (d+1)) f := by
  intro n _
  change f ≫ₐ ((n^(d+1)) • aid _) = n • (S.map ((n^d) • aid _) (aid Y) ≫ₐ f)
  rw [seq_ns,wn,S.map_aid,ns_seq,Mor.seq_aid,Mor.aid_seq,pow_succ,mul_nsmul]

end SpinFresh

end OAI.NumberTheory.Langlands.LatticeModifications
