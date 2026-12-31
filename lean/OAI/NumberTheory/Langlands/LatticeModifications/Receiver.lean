module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLang

/-! The Frobenius equation in an iso-jet torsor. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {t u : ℕ∞} {A B : CommAlgCat.{0} k}


variable {a b c j q c' : isoJet p k n E t A}

private lemma congr {e e'} (h : a = b) (h' : c = c') :
    follow a c e = follow b c' e' := by subst_vars; rfl

private lemma post (e e') : follow (follow a c e) ((reverse ..).app c) e' = a := by
  apply (assoc_follow _ _ _ e (src_reverse_app _).symm).trans
  exact (congr rfl (follow_reverse _ _) (e' := by rw [src_refl_app,e])).trans (follow_refl ..)

private lemma pre (e e') : follow ((reverse ..).app c) (follow c a e) e' = a := by
  apply (assoc_follow _ _ _ (tgt_reverse_app _) e).symm.trans
  exact (congr (reverse_follow _ _) rfl (e' := by rw [tgt_refl_app,e])).trans (refl_follow ..)


lemma follow_post_inj {e e'} (h : follow a c e = follow b c e') : a = b :=
  (post e (by rw [tgt_follow,src_reverse_app])).symm.trans
   ((congr h rfl (e' := by rw [tgt_follow,src_reverse_app])).trans (post ..))

lemma follow_pre_inj {e e'} (h : follow c a e = follow c b e') : a = b :=
  (pre e (by rw [src_follow,tgt_reverse_app])).symm.trans
   ((congr rfl h (e' := by rw [src_follow,tgt_reverse_app])).trans (pre ..))

structure Receives (c q : isoJet p k n E t A) : Prop where
  std : (src ..).app q = latSpace.std p n E A
  target : (tgt ..).app q = (src ..).app c

structure Fires (σ : Equiv.Perm E) (c j : isoJet p k n E t A)
    : Prop extends Receives c j where
  twist : (F p k n t 1 σ).app j = follow j c target

def Wired (σ : Equiv.Perm E) (c : isoJet p k n E t A) : Prop :=
  (tgt ..).app c = (latSpace.F p k n 1 σ).app ((src ..).app c)

def Pref (ht : 0 < t) (j : isoJet p k n E t A) (x : jetPerf p k n E t A) (q : isoJet p k n E t A) :
    Prop :=
  ∃ e, follow ((jetPerf.arrow _ _ _ _ ht).app x) j e = q

variable {ht : 0 < t} {x y : jetPerf p k n E t A}

omit [Finite E] in
lemma Receives.map (h : Receives c q) (φ : A ⟶ B) :
    Receives ((isoJet ..).map φ c) ((isoJet ..).map φ q) :=
  ⟨by rw [Hom.naturality,h.std,latSpace.map_std],
    by rw [Hom.naturality,h.target,Hom.naturality]⟩

lemma Fires.map (h : Fires σ c j) (φ : A ⟶ B) :
    Fires σ ((isoJet ..).map φ c) ((isoJet ..).map φ j) :=
  ⟨h.toReceives.map φ, by rw [Hom.naturality, h.twist, map_follow]⟩

lemma Pref.unique (h : Pref ht j x q) (g : Pref ht j y q) : x = y :=
  (jetPerf.arrow_square ht).app_ext
    (follow_post_inj (h.choose_spec.trans g.choose_spec.symm)) rfl

lemma Pref.eq (h : Pref ht j x q) (g : Pref ht a x q) : j = a :=
  follow_pre_inj (h.choose_spec.trans g.choose_spec.symm)

lemma Pref.map (h : Pref ht j x q) (φ : A ⟶ B) :
    Pref ht ((isoJet ..).map φ j) ((jetPerf ..).map φ x) ((isoJet ..).map φ q) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨by rw [Hom.naturality, Hom.naturality, e, Hom.naturality], ?_⟩
  rw [map_follow]
  exact congr (Hom.naturality ..) rfl

lemma Pref.lower (h : Pref ht j x q) (le : u ≤ t) (hu : 0 < u) :
    Pref hu ((lower le).app j) ((jetPerf.lower le).app x) ((lower le).app q) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨by rw [jetPerf.tgt_arrow,src_lower_app,← e,jetPerf.tgt_arrow], ?_⟩
  rw [lower_follow]
  exact congr (jetPerf.lower_arrow ..).symm rfl

lemma exists_pref (ht : 0 < t)
    (hj : (src ..).app j = latSpace.std p n E A)
    (hq : (src ..).app q = latSpace.std p n E A)
    (e : (tgt ..).app q = (tgt ..).app j) : ∃ x, Pref ht j x q := by
  have e' := e.trans (src_reverse_app _).symm
  obtain ⟨x,hx⟩ := jetPerf.arrow_surj ht (i := follow q ((reverse ..).app j) e')
    (by rw [src_follow,hq]) (by rw [tgt_follow,tgt_reverse_app,hj])
  refine ⟨x, by rw [jetPerf.tgt_arrow,hj], ?_⟩
  refine (congr hx rfl (e' := by rw [tgt_follow,tgt_reverse_app])).trans ?_
  apply (assoc_follow _ _ _ e' (tgt_reverse_app _)).trans
  exact (congr rfl (reverse_follow _ _) (e' := by rw [src_refl_app,e])).trans (follow_refl ..)

lemma Receives.pref (hq : Receives c q) (ht : 0 < t) (hj : Receives c j) :
    ∃ x, Pref ht j x q :=
  exists_pref ht hj.std hq.std (hq.target.trans hj.target.symm)

lemma Receives.split (hq : Receives c q) (ht : 0 < t) (x : jetPerf p k n E t A) :
    ∃ j, Receives c j ∧ Pref ht j x q := by
  let a := (jetPerf.arrow _ _ _ _ ht).app x
  have e : (tgt ..).app ((reverse ..).app a) = (src ..).app q := by
    rw [tgt_reverse_app,hq.std,jetPerf.src_arrow]
  refine ⟨follow _ _ e, ⟨by rw [src_follow,src_reverse_app,jetPerf.tgt_arrow],
    by rw [tgt_follow,hq.target]⟩, by rw [src_follow,src_reverse_app], ?_⟩
  apply (assoc_follow a _ _ (src_reverse_app _).symm e).symm.trans
  rw [tgt_reverse_app] at e
  exact (congr (follow_reverse _ _) rfl (e' := by rw [tgt_refl_app,e])).trans (refl_follow ..)

omit [Finite E] in
lemma Receives.lower (h : Receives c j) (le : u ≤ t) :
    Receives ((lower le).app c) ((lower le).app j) :=
  ⟨by rw [src_lower_app,h.std], by rw [tgt_lower_app,h.target,src_lower_app]⟩

lemma Fires.lower (h : Fires σ c j) (le : u ≤ t) :
    Fires σ ((lower le).app c) ((lower le).app j) :=
  ⟨h.toReceives.lower le, (congrArg (·.app j) (F_lower 1 σ le)).symm.trans
    (by rw [Space.comp_app,h.twist, lower_follow])⟩

omit [Finite E] in
lemma Receives.src_F (h : Receives c j) :
    (src ..).app ((F p k n t 1 σ).app j) = latSpace.std p n E A :=
  (congrArg (·.app j) (F_src 1 σ)).trans (by rw [Space.comp_app,h.std,latSpace.F_std])

lemma Fires.wired (h : Fires σ c j) : Wired σ c := by
  have := congrArg (·.app j) (F_tgt 1 σ)
  rwa [Space.comp_app,Space.comp_app,h.twist,tgt_follow,h.target] at this

structure Charge (σ : Equiv.Perm E) (ht : 0 < t) (c q : isoJet p k n E t A)
    (x : jetPerf p k n E t A) : Prop extends Receives c q where
  pref : Pref ht ((F p k n t 1 σ).app q) x (follow q c target)

lemma Receives.charge (hq : Receives c q) (ht : 0 < t) (hw : Wired σ c) :
    ∃ x, Charge σ ht c q x := by
  obtain ⟨x,hx⟩ := exists_pref ht (hq.src_F (σ := σ))
    ((src_follow _ _ hq.target).trans hq.std) (by
      have := congrArg (·.app q) (F_tgt 1 σ)
      rw [Space.comp_app,Space.comp_app,hq.target] at this
      rw [this, tgt_follow, hw])
  exact ⟨x,hq,hx⟩

lemma Charge.unique (h : Charge σ ht c q x) (g : Charge σ ht c q y) : x = y :=
  h.pref.unique g.pref

lemma Charge.map (h : Charge σ ht c q x) (φ : A ⟶ B) :
    Charge σ ht ((isoJet ..).map φ c) ((isoJet ..).map φ q) ((jetPerf ..).map φ x) := by
  refine ⟨h.toReceives.map φ, ?_⟩
  have := h.pref.map φ
  rwa [map_follow, ← Hom.naturality] at this

lemma Charge.lower (h : Charge σ ht c q x) (le : u ≤ t) (hu : 0 < u) :
    Charge σ hu ((lower le).app c) ((lower le).app q) ((jetPerf.lower le).app x) := by
  refine ⟨h.toReceives.lower le, ?_⟩
  have e := congrArg (·.app q) (F_lower 1 σ le)
  rw [Space.comp_app,Space.comp_app] at e
  have := h.pref.lower le hu
  rwa [lower_follow, e] at this

private lemma lang_pref (h : Pref ht j x q) (hj : Receives c j) (hq : Receives c q) :
    Pref ht ((F p k n t 1 σ).app q) ((jetPerf.lang p k n σ t).app x)
      (follow ((jetPerf.arrow _ _ _ _ ht).app x) ((F p k n t 1 σ).app j)
        (by rw [jetPerf.tgt_arrow,hj.src_F])) := by
  refine ⟨by rw [jetPerf.tgt_arrow,hq.src_F], ?_⟩
  obtain ⟨e,rfl⟩ := h

  let f := F p k n t 1 σ
  let ar := jetPerf.arrow p k n E ht
  let g := (jetPerf.frob p k n σ t).app x
  have m : (tgt ..).app (ar.app g) = (src ..).app (f.app j) :=
    (jetPerf.tgt_arrow ..).trans hj.src_F.symm
  have v : f.app (follow _ _ e) = follow _ _ m :=
    (F_follow _ _ _ _ _ (by rw [jetPerf.F_arrow]; exact m)).trans
      (congr (jetPerf.F_arrow ..) rfl)
  refine (congr rfl v (e' := by rw [src_follow,jetPerf.tgt_arrow,jetPerf.src_arrow])).trans ?_
  refine (assoc_follow _ _ _ (by rw [jetPerf.tgt_arrow,jetPerf.src_arrow]) m).symm.trans ?_
  apply congr _ rfl
  rw [← jetPerf.arrow_mul, jetPerf.lang_def]
  exact congrArg ar.app (mul_inv_cancel_left g x)

lemma Charge.iff (g : Charge σ ht c q y) (hj : Receives c j) (h : Pref ht j x q) :
    Fires σ c j ↔ (jetPerf.lang p k n σ t).app x = y := by
  have lp := lang_pref (σ := σ) h hj g.toReceives
  obtain ⟨e,rfl⟩ := h
  have p := g.pref
  rw [assoc_follow _ _ _ e hj.target] at p
  constructor
  · intro hf
    have eq := congr rfl hf.twist (a := (jetPerf.arrow _ _ _ _ ht).app x)
      (e := by rw [jetPerf.tgt_arrow,hj.src_F]) (e' := by rw [src_follow,e])
    rw [eq] at lp
    exact lp.unique p
  · intro h
    rw [h] at lp
    exact ⟨hj, follow_pre_inj (lp.choose_spec.symm.trans p.choose_spec)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
