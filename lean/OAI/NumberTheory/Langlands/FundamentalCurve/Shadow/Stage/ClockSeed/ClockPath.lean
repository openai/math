module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Clocks transfer when gates agree set-theoretically

Two records to the unary context carry the seed clock over to two clocks.
If their gates agree up to divisibility of powers after quotienting the
chart (e.g., double chart of FC site), the clocks represent the same
component there. We can keep the gates fixed while freshening the mask.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed

open Forms

variable {k W : Type} [CommRing k] {P : Pool W}
  {M N : Type} {m : M → Model k P} {n : N → Model k P}
  {B : Stage m} (C : B.ClockSeed) {A : Stage n} {u v : A.Subst B}
  {S : Type} [CommRing S] (f : A.Chart →+* S)

/-- Countably many rows suffice for gates and detector solutions. -/
private structure Support (rows : Set P.I) : Prop where
  small : rows.Countable
  gate (p : ℕ) : ∃ I : Finset P.I, C.row ∉ I ∧ ↑I ⊆ rows ∧ C.clock.r p ∈ B.word I
  detector (p q : ℕ) : p ≠ q → ∃ I : Finset P.I, ↑I ⊆ rows ∧
    ∀ e, Thin e → ∃ w ∈ B.word I, ∃ z,
      (∀ n, z n ∈ B.word I) ∧
      Detects C.clock.mask (C.clock.r p) (C.clock.r q) e w z

private theorem exists_support : ∃ rows, Support C rows := by
  choose I h₁ h₂ using C.gate
  choose J h₃ using C.detector
  let s : Set P.I := ⋃ p, (I p : Set P.I)
  let t : Set P.I := ⋃ p, ⋃ q, ⋃ h, (J p q h : Set P.I)
  have hs : s.Countable := Set.countable_iUnion fun _ => (Finset.countable_toSet _)
  have ht : t.Countable := Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    Set.countable_iUnion fun _ => (Finset.countable_toSet _)
  refine ⟨s ∪ t, hs.union ht, fun p => ⟨_, h₁ p, ?_, h₂ p⟩, fun p q h => ⟨_, ?_, h₃ p q h⟩⟩
  · exact fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨p,h⟩)
  · exact fun _ h' => Or.inr (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨h,h'⟩⟩⟩)

/-- One-way transfer. Supply the gate quotient supported off the mask row. -/
private theorem trans (h : C.Packs u v) {D} (hd : Support C D)
    (r : u.Record) (t : v.Record)
    (fresh : r C.row ∉ t '' D)
    (gates : ∀ p, ∃ (I : Finset P.I), r C.row ∉ I ∧ ∃ b ∈ A.word I,
      ∃ a : ℕ, 0 < a ∧ f ((C.atRecord v t).r p) ^ a = f ((C.atRecord u r).r p) * f b) :
    ((C.atRecord u r).map f).Transfers ((C.atRecord v t).map f) := by
  have powPack (I) (hi : r C.row ∉ I) (b : A.Chart) (hb : b ∈ A.word I) :
      ((C.atRecord u r).map f).mask.Packable (fun n : ℕ => f b ^ n) := by
    simpa only [map_pow] using! Mask.Packable.map (h.powers r hi hb) f
  refine ⟨fun p => ?_, fun {p q} hpq e he => ?_⟩
  · obtain ⟨I,hi,b,hb,a,ha,he⟩ := gates p
    exact ⟨a, f b, ha, he, powPack I hi b hb⟩
  · obtain ⟨I,hI,hdet⟩ := hd.detector p q hpq
    obtain ⟨w,hw,z,hz,hd⟩ := hdet e he
    have hj : r C.row ∉ I.map t.emb := by
      rw [Finset.mem_map]
      rintro ⟨j,hj,he⟩
      exact fresh ⟨j,hI hj,he⟩
    refine ⟨_, _, (hd.map (v.map t).toRingHom).map f,
      powPack _ hj _ (v.map_mem hw t), ?_⟩
    exact Mask.Packable.map (h.cross r t z hj (fun i => v.map_mem (hz i) t)) f

private theorem trans_same (h : C.Packs u v) {D} (hd : Support C D)
    (r : u.Record) (t : v.Record)
    (fresh : r C.row ∉ t '' D)
    (gates : (C.atRecord u r).r = (C.atRecord v t).r) :
    ((C.atRecord u r).map f).Transfers ((C.atRecord v t).map f) := by
  refine trans C f h hd r t fresh fun p => ⟨∅, Finset.notMem_empty _, 1, one_mem _, 1, by decide, ?_⟩
  rw [pow_one, gates, map_one, mul_one]

open Cardinal

private theorem freshen (h : C.Packs u u) {D} (hd : Support C D)
    (r : u.Record) {E : Set P.I} (he : E.Countable) :
    ∃ t : u.Record, (C.atRecord u t).r = (C.atRecord u r).r ∧
      Clock.Edge ((C.atRecord u r).map f) ((C.atRecord u t).map f) ∧
      t C.row ∉ E ∧ t '' D ⊆ insert (t C.row) (r '' D) := by
  classical
  let i := r C.row
  let b := A
  let D' := r '' D
  have hc := (((hd.small.image r).union he).insert i)
  obtain ⟨j,heq,hj⟩ := b.fresh _ ((mk_le_aleph0_iff.mpr hc).trans_lt
    (aleph0_le_continuum.trans_lt P.large)) (b.color i)
  have hjD : j ∉ D' := fun h => hj (.inr (.inl h))
  have hjE : j ∉ E := fun h => hj (.inr (.inr h))
  let σ := Equiv.swap i j
  have hσ (x) : b.color (σ x) = b.color x := by
    by_cases hx : x = i
    · subst x; simpa only [σ, Equiv.swap_apply_left] using heq
    by_cases hy : x = j
    · subst x; simpa only [σ, Equiv.swap_apply_right] using heq.symm
    rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne hx hy]
  let t : u.Record := ⟨r.emb.trans σ.toEmbedding, fun x => (hσ (r x)).trans (r.label x)⟩
  have ht : t C.row = j := Equiv.swap_apply_left i j
  have ht' (x) (hx : x ∈ D) (hne : x ≠ C.row) : t x = r x :=
    Equiv.swap_apply_of_ne_of_ne (r.injective.ne hne) (fun e => hjD ⟨x,hx,e⟩)
  have hr : (C.atRecord u t).r = (C.atRecord u r).r := by
    funext p
    obtain ⟨I,hi,hI,hp⟩ := hd.gate p
    exact u.map_congr hp fun x hx =>
      ht' x (hI hx) (fun e => hi (e ▸ hx))
  refine ⟨t, hr, ⟨trans_same C f h hd r t ?_ hr.symm,
    trans_same C f h hd t r (by rw [ht]; exact hjD) hr⟩, by rwa [ht], ?_⟩
  · rintro ⟨x,hx,e⟩
    refine hjD ⟨x,hx,σ.injective ?_⟩
    exact e.trans (Equiv.swap_apply_right i j).symm
  · rintro _ ⟨x,hx,rfl⟩
    by_cases e : x = C.row
    · exact Or.inl (congrArg t e)
    · exact Or.inr ⟨x,hx,(ht' x hx e).symm⟩

private theorem collect (hf : Function.Surjective f) (a b : ℕ → A.Chart)
    (hg : ∀ p, ∃ n : ℕ, 0 < n ∧ f (a p) ∣ f (b p) ^ n) :
    ∃ E : Set P.I, E.Countable ∧ ∀ i ∉ E, ∀ p,
      ∃ I : Finset P.I, i ∉ I ∧ ∃ d ∈ A.word I,
        ∃ n : ℕ, 0 < n ∧ f (b p) ^ n = f (a p) * f d := by
  have h (p : ℕ) : ∃ d, ∃ n : ℕ, 0 < n ∧ f (b p) ^ n = f (a p) * f d := by
    obtain ⟨n,hn,x,hx⟩ := hg p
    obtain ⟨d,rfl⟩ := hf x
    exact ⟨d,n,hn,hx⟩
  choose d hd using h
  choose I hI using fun p => (d p).cover
  exact ⟨⋃ p, ↑(I p), Set.countable_iUnion fun _ => Finset.countable_toSet _,
    fun i hi p => ⟨I p, fun him => hi (Set.mem_iUnion.mpr ⟨p,him⟩), d p, hI p, hd p⟩⟩

/-- If on a quotient of the chart the gates defining two pulled-back clocks
have the same radical, the clocks represent the same component there. -/
theorem path (huu : C.Packs u u) (hvv : C.Packs v v)
    (huv : C.Packs u v) (hvu : C.Packs v u)
    (hf : Function.Surjective f) (r : u.Record) (t : v.Record)
    (hrt : ∀ p, ∃ n : ℕ, 0 < n ∧ f ((C.atRecord u r).r p) ∣ f ((C.atRecord v t).r p) ^ n)
    (htr : ∀ p, ∃ n : ℕ, 0 < n ∧ f ((C.atRecord v t).r p) ∣ f ((C.atRecord u r).r p) ^ n) :
    Clock.Path ((C.atRecord u r).map f) ((C.atRecord v t).map f) := by
  obtain ⟨D,hd⟩ := exists_support C
  obtain ⟨E,hE,gates⟩ := collect f hf _ _ hrt
  obtain ⟨F,hF,gates'⟩ := collect f hf _ _ htr
  obtain ⟨r',hr,er,hr',_⟩ := freshen C f huu hd r (hE.union (hd.small.image t))
  obtain ⟨t',ht,et,ht',hsub⟩ := freshen C f hvv hd t
    ((hF.union (hd.small.image r')).insert (r' C.row))
  refine .tail (.tail (.single er) ?_) et.symm
  refine ⟨trans C f huv hd r' t' ?_ ?_, trans C f hvu hd t' r'
    (fun e => ht' (.inr (.inr e))) ?_⟩
  · intro e
    rcases hsub e with eq|he
    · exact ht' (.inl eq.symm)
    · exact hr' (.inr he)
  · rw [hr,ht]
    exact gates _ (fun e => hr' (.inl e))
  · rw [hr,ht]
    exact gates' _ (fun e => ht' (.inr (.inl e)))

/-- Freshen the exceptional row while keeping the gates. -/
theorem fresh (hu : C.Packs u u) (r : u.Record) {E : Set P.I} (hE : E.Countable) :
    ∃ t : u.Record, (C.atRecord u t).r = (C.atRecord u r).r ∧
      Clock.Edge (C.atRecord u r) (C.atRecord u t) ∧ t C.row ∉ E := by
  obtain ⟨D,hd⟩ := exists_support C
  obtain ⟨t,hrt,he,ht,_⟩ := freshen C (.id _) hu hd r hE
  rw [Clock.map_id, Clock.map_id] at he
  exact ⟨t,hrt,he,ht⟩

theorem rowPath (h : C.Packs (.refl B) (.refl B)) (r t : B.Rows)
    (hrt : ∀ p, ∃ n : ℕ, 0 < n ∧ B.rowMap r (C.clock.r p) ∣ B.rowMap t (C.clock.r p) ^ n)
    (htr : ∀ p, ∃ n : ℕ, 0 < n ∧ B.rowMap t (C.clock.r p) ∣ B.rowMap r (C.clock.r p) ^ n) :
    Clock.Path (C.clock.map (B.rowMap r).toRingHom) (C.clock.map (B.rowMap t).toRingHom) := by
  have hp := C.path (.id _) h h h h (fun x => ⟨x,rfl⟩) r t hrt htr
  rw [Clock.map_id, Clock.map_id] at hp
  exact hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed
