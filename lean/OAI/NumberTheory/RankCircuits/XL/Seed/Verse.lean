module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Crisp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

namespace Spy
variable [Finite G] (S : Spy p G)

/-- Suitable negative branch if needed. -/
def Sight (e : Eye p G) :=
  ∀ {A : Type} [AddCommGroup A] (r : Dance G A), Pale p A → S.Dimmed r →
    ∀ x, e.blot r x = 0

def Verse (r : Dance G A) :=
  ∀ (Q : Subgroup G) (g), Subgroup.zpowers g = Q → Nat.card Q = p →
    ∀ e, S.Sight e → e.Lucid r Q

def Poem (r : Dance G A) :=
  ∀ (Q : Subgroup G) (g), Subgroup.zpowers g = Q → Nat.card Q = p →
    ∀ e, S.Sight e → e.Vivid r Q g

def Winged (p : Nat.Primes) (r : Dance G A) :=
  ∀ (Q : Subgroup G), Nat.card Q = p → r.Airy Q

lemma Winged.verse (h : Winged p r) : S.Verse r :=
  fun Q _ _ ord e _ ↦ Eye.Lucid.of_airy e (h Q ord)

lemma Poem.verse [Finite A] {S : Spy p G} (h : S.Poem r) : S.Verse r :=
  fun Q g gen ord e a ↦ (h Q g gen ord e a).lucid gen ord

lemma Dimmed.verse {S : Spy p G} (h : S.Dimmed r) (pale : Pale p A) : S.Verse r :=
  fun _ _ _ _ _ a x _ ↦ by rw [a r pale h x]; exact zero_mem _

def sil (r : Dance G A) := (S.beat.duet r).still

def Accurate (T : Test p G) :=
  ∀ {A : Type} [AddCommGroup A] (r : Dance G A), Pale p A → S.Verse r →
    T.val r = logSize (S.sil r)

lemma broad_accurate (F : Broad p G) :
    F.toSpy.Accurate (F.fan.test.duet F.beat) := by
  intro X _ r pale h
  apply F.fan.test_eq pale.duet
  rcases F.hp with hp | hp
  · exact F.fan.eye.light_airy pale.duet
      ((F.three_airy hp).duet_left F.fan.ord (pale_sl p) r)
  · let Q := F.fan.Q
    have : IsCyclic Q := isCyclic_of_prime_card F.fan.ord
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Q)
    have gen : Subgroup.zpowers g.val = Q := by
      refine le_antisymm (Subgroup.zpowers_le.mpr g.2) (fun x hx ↦ ?_)
      obtain ⟨n,hn⟩ := hg ⟨x,hx⟩
      exact ⟨n,congrArg Subtype.val hn⟩
    have a : F.toSpy.Sight F.fan.eye := fun _ p h ↦ F.five_off hp p h
    exact (h Q _ gen F.fan.ord _ a).duet (F.five_sign hp) F.fan.ord pale

lemma accurate : ∃ T : Test p G, S.Accurate T := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · exact ⟨_,broad_accurate ⟨S,S.full d⟩⟩
  · have cp := (p.2.coprime_iff_not_dvd.mpr d).symm
    exact ⟨(stillTest cp).duet S.beat, fun _ _ _ ↦ rfl⟩

lemma Dimmed.mass_zero {S : Spy p G} (d : S.Dimmed r)
    (pale : Pale p A) : logSize (S.sil r) = 0 := by
  have : Subsingleton (S.sil r) :=
    subsingleton_of_forall_eq 0 fun x ↦ Subtype.ext (DFunLike.ext _ _
      (d.zero pale (duet_still.mp x.2)))
  simp [logSize]

end Spy

lemma Dance.Short.finite [Finite A] [Finite C]
    (e : Short r s t i j) : Finite B := by
  have cn := card_ses e.inj e.surj e.exact
  exact (Nat.card_pos_iff.mp (cn.symm ▸ Nat.mul_pos Nat.card_pos Nat.card_pos)).2

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
    {u : Dance G D} {w : Dance G E} {l : C →+ D} {q : D →+ E}

lemma Test.balanced [Finite B] [Finite D] (T : Test p G)
    (h1 : Short r s t i j) (h2 : Short t u w l q)
    {f : D →+ B} (v : u.Sync s f) (pair : Pairing p f (l.comp j)) :
    T.val v.ker + T.val r = T.val v.cok + T.val w := by
  have h : s.Sync u (l.comp j) := fun g x ↦ by
    rw [AddMonoidHom.comp_apply,h1.right,h2.left]; rfl
  have k : T.val r = T.val h.ker := by
    let k := i.codRestrict (l.comp j).ker (fun x ↦ by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,h1.vanish,map_zero])
    have uk : r.Sync h.ker k := fun g x ↦ Subtype.ext (h1.left ..)
    have inj : Injective k := fun _ _ eq ↦ h1.inj (congrArg Subtype.val eq)
    refine T.iso uk (pair.swap.pale.1.inj inj) ⟨inj,?_⟩
    intro x
    obtain ⟨a,ha⟩ := (h1.exact x.val).mp (h2.inj (by rw [map_zero]; exact x.2))
    exact ⟨_,Subtype.ext ha⟩
  have m : T.val h.cok = T.val w := by
    let m := QuotientAddGroup.lift (l.comp j).range q
      (by rintro _ ⟨x,rfl⟩; exact h2.vanish (j x))
    have vm : h.cok.Sync w m := fun g x ↦ by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact h2.right g x
    refine T.iso vm pair.swap.pale.2 ⟨?_,?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨c,hc⟩ := (h2.exact _).mp hx
      obtain ⟨b,rfl⟩ := h1.surj c
      exact (QuotientAddGroup.eq_zero_iff x).mpr ⟨_,hc⟩
    · intro x
      obtain ⟨d,rfl⟩ := h2.surj x
      exact ⟨QuotientAddGroup.mk' _ d,rfl⟩
  rw [k,← m,T.balance v h pair]

namespace Spy
lemma verse_balance [Finite G] [Finite B] [Finite C]
    (S : Spy p G) (h1 : Short r s t i j) (h2 : Short t u w l q)
    {f : D →+ B} (v : u.Sync s f) (pair : Pairing p f (l.comp j))
    (pa : Pale p A) (va : S.Verse r)
    (pe : Pale p E) (we : Winged p w)
    (pb : S.Poem s) (pc : S.Poem t) (dim : S.Dimmed v.cok) :
    Nat.card (S.sil v.ker) * Nat.card (S.sil r) = Nat.card (S.sil w) := by
  have := pe.fin
  have := h2.finite
  have vd : S.Verse u :=
    fun Q g gen ord e a ↦ (pc.verse Q g gen ord e a).short h2 (we Q ord)
  have vx : S.Verse v.ker :=
    fun Q g gen ord e a ↦
      (vd Q g gen ord e a).kernel v (gen ▸ Subgroup.mem_zpowers g)
        (pb Q g gen ord e a) pair.pale.1 (a _ pair.pale.2 dim)
  obtain ⟨T,acc⟩ := S.accurate
  have c := T.balanced h1 h2 v pair
  rw [acc _ pair.pale.1 vx,acc _ pa va,acc _ pair.pale.2 (dim.verse pair.pale.2),
    acc _ pe (we.verse S),dim.mass_zero pair.pale.2,zero_add] at c
  have pos {X : Type} [AddCommGroup X] (r : Dance G X) (pale : Pale p X) :
      (0:ℝ) < Nat.card (S.sil r) :=
    have : Finite (S.sil r) := (pale.duet.sub _).fin
    Nat.cast_pos.mpr Nat.card_pos
  apply_fun Real.exp at c
  rw [Real.exp_add,logSize,logSize,logSize,
    Real.exp_log (pos _ pair.pale.1),Real.exp_log (pos _ pa),Real.exp_log (pos _ pe)] at c
  exact_mod_cast c

lemma Winged.prod [Finite G] (h : Winged p r) (k : Winged p s) :
    Winged p (r.prod s) :=
  fun Q gen ↦ (h Q gen).prod (k Q gen)

lemma verse_trivial [Finite G] (S : Spy p G) (A : Type) [AddCommGroup A] :
    S.Verse (Dance.trivial G A) := by
  intro Q g gen ord e a x hx
  rw [Eye.blot_apply]
  simp

lemma Verse.prod [Finite G] {S : Spy p G} (h : S.Verse r) (k : S.Verse s) :
    S.Verse (r.prod s) := by
  have i : (r.prod s).Sync r (AddMonoidHom.fst A B) := fun _ _ ↦ rfl
  have j : (r.prod s).Sync s (AddMonoidHom.snd A B) := fun _ _ ↦ rfl
  intro Q g gen ord e a x hx
  obtain ⟨u,hu⟩ := h Q g gen ord e a _ (i.map_fixed hx)
  obtain ⟨v,hv⟩ := k Q g gen ord e a _ (j.map_fixed hx)
  refine ⟨(u,v),?_⟩
  rw [product_sweep]
  exact Prod.ext (hu.trans (e.blot_map i _).symm) (hv.trans (e.blot_map j _).symm)
