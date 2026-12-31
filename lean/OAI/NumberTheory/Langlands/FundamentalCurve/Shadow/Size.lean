module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Move

/-!
# Sizes and full palettes

The pool may be chosen arbitrarily large. Crucially, increasing the row
multiplicity does not inflate the number of tokens: the spectator
reindexing built into their definition lets us read any token on a much
smaller set.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open Cardinal
universe u

namespace Size
variable {I J : Type u} {h : Cardinal.{u}}

theorem prod_bound (hh : ℵ₀ ≤ h) (hi : #I ≤ h) (hj : #J ≤ h) : #(I × J) ≤ h := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hh hi hj

theorem sigma_bound {F : I → Type u} (hh : ℵ₀ ≤ h) (hi : #I ≤ h)
    (hf : ∀ i, #(F i) ≤ h) : #(Sigma F) ≤ h := by
  rw [mk_sigma]
  refine (sum_le_sum _ _ hf).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le hh hi le_rfl

theorem finset_bound (hh : ℵ₀ ≤ h) (hi : #I ≤ h) : #(Finset I) ≤ h := by
  cases finite_or_infinite I
  · let := Fintype.ofFinite I
    exact (lt_aleph0_of_finite _).le.trans hh
  · rwa [mk_finset_of_infinite]

end Size

variable {W k : Type u} [CommRing k] {P : Pool W}
variable {M : Type u} {m : M → Model k P}


/-- Pool of a given capacity. -/
def Pool.ofCardinal (W : Type u) (κ : Cardinal.{u}) (hw : #W ≤ κ) (hc : 𝔠 < κ) :
    Pool W where
  I := W × κ.out
  κ := κ
  wire := Prod.fst
  large := hc
  size := Size.prod_bound (aleph0_le_continuum.trans hc.le) hw (mk_out κ).le
  fiber w := by
    let e : {i : W × κ.out // i.1 = w} ≃ κ.out :=
      { toFun := fun i => i.1.2
        invFun := fun j => ⟨(w,j),rfl⟩
        left_inv := by rintro ⟨⟨w',j⟩,rfl⟩; rfl
        right_inv := fun _ => rfl }
    exact (mk_congr e).trans (mk_out κ)

theorem Pool.smallRows (P : Pool W) {h : Cardinal.{u}}
    (hh : ℵ₀ ≤ h) (hw : #W ≤ h) (hk : h ≤ P.κ) :
    ∃ X : Set P.I, #X ≤ h ∧
      ∀ s : Finset P.I, ∃ e : P.Moveˣ, ∀ i ∈ s, e.val i ∈ X := by
  classical
  have hprod : #(W × h.out) ≤ h := Size.prod_bound hh hw (mk_out h).le
  obtain ⟨p⟩ := Place.nonempty_of_large
    (Prod.fst : W × h.out → W) P.wire
    (fun w => (hprod.trans hk).trans (P.fiber w).ge)
  refine ⟨Set.range p, (mk_le_of_surjective Set.rangeFactorization_surjective).trans hprod,
    fun s => ?_⟩
  obtain ⟨f⟩ : Nonempty (s ↪ h.out) :=
    (le_def _ _).mp (by rw [mk_out]; exact (lt_aleph0_of_finite _).le.trans hh)
  let g (i) := if hi : i ∈ s then p (P.wire i, f ⟨i,hi⟩) else i
  have hg i (hi : i ∈ s) : g i = p (P.wire i, f ⟨i,hi⟩) := dite_eq_left hi
  have inj : Set.InjOn g s := by
    intro i hi j hj hij
    rw [hg i hi, hg j hj] at hij
    exact congrArg Subtype.val (f.injective (congrArg Prod.snd (p.injective hij)))
  obtain ⟨e,he⟩ := Place.exists_unit P.wire s g inj
    (fun i hi => by rw [hg i hi]; exact p.label _)
  refine ⟨e,fun i hi => ?_⟩
  rw [he i hi, hg i hi]
  exact Set.mem_range_self _

namespace Size

/-- Words supported in X. -/
abbrev Words {I : Type u} (X : Set I) :=
  {s : Finset I // ∀ i ∈ s, i ∈ X}

theorem words_bound {I : Type u} {h : Cardinal.{u}} {X : Set I}
    (hh : ℵ₀ ≤ h) (hx : #X ≤ h) : #(Words X) ≤ h := by
  let emb : X ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let f (s : Finset X) : Words X := ⟨s.map emb, by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    exact x.2⟩
  have hf : Function.Surjective f := by
    intro s
    let g : s.val ↪ X :=
      ⟨fun i => ⟨i,s.2 i i.2⟩, fun _ _ h => Subtype.ext (congrArg (fun x : X => x.val) h)⟩
    refine ⟨s.val.attach.map g, Subtype.ext ?_⟩
    change (s.val.attach.map g).map emb = s.val
    rw [Finset.map_map]
    exact Finset.attach_map_val
  exact (mk_le_of_surjective hf).trans (finset_bound hh hx)

abbrev SmallTests (m : M → Model k P) (X : Set P.I) :=
  Σ _ : X, Σ a, Σ s : Words X, (m a).onWord s

def encode (X : Set P.I) (t : Token m) : W × Set (SmallTests m X) :=
  (t.wire, {p | t.seed p.1 p.2.1 p.2.2.1 p.2.2.2})

theorem decode {X : Set P.I}
    (hx : ∀ s : Finset P.I, ∃ e : P.Moveˣ, ∀ i ∈ s, e.val i ∈ X)
    {t t' : Token m} (he : encode X t = encode X t')
    {i a s x} (h : t.seed i a s x) : t'.seed i a s x := by
  obtain ⟨e,heX⟩ := hx s
  let s' : Words X := ⟨s.map e.val.emb, by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    exact heX k hk⟩
  have h' := t.move e.val h
  let p : SmallTests m X :=
    ⟨⟨_,heX i (t.valid h).2.1⟩, a, s', ⟨_,(t.valid h').2.2⟩⟩
  have hp : p ∈ (encode X t').2 := by rw [← he]; exact h'
  change t'.seed _ _ _ _ at hp
  have hm := t'.move e⁻¹.val hp
  simpa only [p, s', Place.inv_val_val, Place.map_inv_val_val, Model.move_inv_val_val] using hm

end Size

/-- Bound token count independently of pool capacity. -/
theorem token_bound {h : Cardinal.{u}} (hh : ℵ₀ ≤ h)
    (hw : #W ≤ h) (hk : h ≤ P.κ) (hm : #M ≤ h)
    (hb : ∀ a s, #((m a).onWord s) ≤ h) :
    #(Token m) ≤ 2 ^ h := by
  obtain ⟨X,hX,hx⟩ := P.smallRows hh hw hk
  have htests : #(Size.SmallTests m X) ≤ h :=
    Size.sigma_bound hh hX (fun _ => Size.sigma_bound hh hm fun a =>
      Size.sigma_bound hh (Size.words_bound hh hX) (fun s => hb a s))
  have inj : Function.Injective (Size.encode (m := m) X) := by
    intro t t' he
    ext
    · exact congrArg Prod.fst he
    · exact ⟨Size.decode hx he, Size.decode hx he.symm⟩
  have hpow := (cantor h).le
  refine (mk_le_of_injective inj).trans
    (Size.prod_bound (hh.trans hpow) (hw.trans hpow) ?_)
  rw [mk_set]
  exact power_le_power_left (by simp) htests

/-- Empty seed token. -/
def Token.empty (m : M → Model k P) (w : W) : Token m where
  wire := w
  seed _ _ _ _ := False
  valid := False.elim
  move _ := False.elim
  commute := False.elim

/-- A full palette exists if the number of tokens fits. -/
theorem palette_nonempty (hs : #(Token m) ≤ P.κ) : Nonempty (Palette m) := by
  classical
  have hprod : #(Token m × P.κ.out) ≤ P.κ :=
    Size.prod_bound (aleph0_le_continuum.trans P.large.le) hs (mk_out _).le
  obtain ⟨p⟩ := Place.nonempty_of_large
    (fun x : Token m × P.κ.out => x.1.wire) P.wire
    (fun w => hprod.trans (P.fiber w).ge)
  let color (i) := if h : ∃ x, p x = i then h.choose.1 else Token.empty m (P.wire i)
  have cp (x) : color (p x) = x.1 := by
    have hx : ∃ y, p y = p x := ⟨x,rfl⟩
    unfold color
    rw [dite_eq_left hx, p.injective hx.choose_spec]
  refine ⟨⟨color, ?_, ?_⟩⟩
  · intro i
    by_cases h : ∃ x, p x = i
    · obtain ⟨x,rfl⟩ := h
      rw [cp]
      exact (p.label _).symm
    · simp only [color,dite_eq_right h,Token.empty]
  · intro t
    apply le_antisymm ((mk_subtype_le _).trans P.size)
    let f (y : P.κ.out) : {i // color i = t} := ⟨p (t,y), cp (t,y)⟩
    have inj : Function.Injective f :=
      fun _ _ e => congrArg Prod.snd (p.injective (congrArg Subtype.val e))
    exact (mk_out _).ge.trans (mk_le_of_injective inj)

/-- Deterministic choice of palette. -/
noncomputable def Palette.fullChoice (m : M → Model k P) (hs : #(Token m) ≤ P.κ) : Palette m :=
  (palette_nonempty hs).some

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
