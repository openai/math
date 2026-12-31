module

public import OAI.NumberTheory.Langlands.Feed

/-!
# Discard a register at controlled cost

Matrix units in that register permit comparison to a repeated flag.
The switching property survives taking a leading grade. And also
evaluation on a family preserving the input flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag
open bipro
open scoped Ac

variable {A : Ac} [Abel A] {X : A}
  {I J : Type*} [Finite I] [Finite J] {n k : ℕ}

section
variable (F : NFlag n (Sb (copies I X)))

theorem close_head (o : LinearOrder I) (i : I)
    (h : ∀ a b : I, Loss (proj _ b ≫ₐ incl (fun _ => X) a) F F k) :
    Close F (direct (fun _ : I => F.head o i)) k := by
  constructor
  · intro l
    apply Sb.le_prodPi_iff.mpr
    intro b x
    rintro ⟨y,hy,rfl⟩
    rw [ge_head, Sb.mem_head]
    refine ⟨_, h i b l hy, ?_, ?_⟩
    · intro j hij
      rw [Mor.seq_apply, ← Mor.seq_apply _ (proj _ _), incl_proj_ne _ hij.ne]
      simp
    · simp
  · intro l
    apply Sb.prodPi_le_iff.mpr
    intro a x hx
    rw [ge_head, Sb.mem_head] at hx
    obtain ⟨y,hy,-,rfl⟩ := hx
    simpa using h a i l hy

variable [Measured A]

theorem Close.switch [Nonempty I] {F G : NFlag n (Sb (copies I X))}
    (h : Close F G k) : F.switchRms ≤ G.switchRms + 2 * k := by
  let u := F.replicate I
  let v := G.replicate I
  have s := u.rms_triangle v F.other
  have r := v.rms_triangle G.other F.other
  have e : G.other.rms F.other = u.rms v := by
    rw [other, other, rms_reindex, rms_comm]
  have d : u.rms v ≤ k := by
    unfold u v
    rw [rms_replicate]
    exact rms_le _ _ _ h.1 h.2
  change u.rms F.other ≤ v.rms G.other + _
  linarith

@[simp] theorem switch_replicate (J : Type*) [Finite J] [Nonempty J] :
    (F.replicate J).switchRms = F.switchRms := by
  let e : (J × I) × (J × I) ≃ (J × J) × (I × I) :=
    ⟨fun ((a,b),(c,d)) => ((a,c),(b,d)), fun ((a,c),(b,d)) => ((a,b),(c,d)),
     fun _ => rfl, fun _ => rfl⟩
  have h : ((F.replicate J).replicate _).reindex e =
      (F.replicate I).replicate (J × J) := by
    ext : 1; apply Sb.ext_tuple
    simp [e, Prod.forall]
    exact fun _ => ⟨fun m a b c => m a c b, fun m a b c => m a c b⟩
  have g : (F.replicate J).other.reindex e = F.other.replicate (J × J) := by
    ext : 1; apply Sb.ext_tuple
    simp [e, other, Prod.forall]
    exact fun _ => ⟨fun m a b c => m b c a, fun m a b c => m c a b⟩
  rw [switchRms, ← rms_reindex _ _ e, h, g, rms_replicate]
  rfl

end

def spike (a b : I) : Matrix I I ℚ := by
  classical
  exact Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

def units (J : Type*) (a b : I) : Matrix (I × J) (I × J) ℚ :=
  blockMat (Equiv.refl _) (Equiv.refl _) (spike a b)

variable (F : NFlag n (Sb (copies (I × J) X)))

theorem close_units [QLinear A] (o : LinearOrder I) (i : I)
    (h : ∀ a b, F.MatLoss (units J a b) k) :
    Close F (((F.group (Equiv.refl _)).head o i).replicate I) k := by
  let G := F.group (Equiv.refl _)
  have f : Close G (direct (fun _ : I => G.head o i)) k := by
    apply close_head
    intro a b
    have s := MatLoss.group (Equiv.refl _) (h a b)
    have e (Y : A) : scalar Y (spike a b) = proj _ b ≫ₐ incl (fun _ => Y) a := by
      refine bipro.ext fun i j => ?_
      rw [entry_scalar, spike, Matrix.of_apply, entry, Mor.seq_assoc, ← Mor.seq_assoc]
      by_cases ha : i = a
      · by_cases hb : j = b
        · simp [ha,hb]
        · simp [ha,hb, incl_proj_ne _ hb]
      · simp [ha, incl_proj_ne _ (Ne.symm ha)]
    rw [← e]; exact s
  unfold G group at f
  replace f := f.along (copies.packProd _ (Equiv.refl _)).symm.symm
  rw [along_symm] at f
  exact f

theorem head_switch [Measured A] [QLinear A] [Nonempty J] (o : LinearOrder I) (i : I)
    (h : ∀ a b, F.MatLoss (units J a b) k) :
    F.switchRms ≤ ((F.group (Equiv.refl _)).head o i).switchRms + 2 * k := by
  have := Nonempty.intro i
  simpa using (F.close_units o i h).switch

theorem feed_replicate (G : NFlag n (Sb (copies J X))) (t : Feed I X)
    (free : ∀ i, Loss (bipro.map (fun _ => t.act i)) G G 0) :
    (G.replicate I).feed t = G := by
  let f := (copies.packProd X (Equiv.refl _)).hom ≫ₐ t.emit J
  have e (i) : incl _ i ≫ₐ f = bipro.map (fun _ => t.act i) := by
    refine ext_out fun j => ?_
    have g := copies.pack_join (Equiv.refl _) X i j
    rw [incl_map, ← Mor.seq_assoc, ← g]
    simp [f, Feed.emit]
  ext l : 1
  rw [ge_feed, replicate, tile, ge_along, ge_direct, ← Mor.seq_push]
  apply le_antisymm
  · rw [Mor.push_le_iff, Sb.prodPi_le_iff]
    intro i
    rw [← Mor.seq_pull, e, ← Mor.push_le_iff]
    exact Mor.sends_iff_push.mp (free i l)
  · obtain ⟨i,hi⟩ := t.unit
    intro x hx
    refine ⟨incl (fun _ => copies J X) i x, Sb.incl_mem_prodPi.mpr hx, ?_⟩
    rw [← Mor.seq_apply, e i, hi, map_aid]
    simp

theorem Loss.map_group {K : Type*} [Finite K] {Y : A}
    {G : NFlag n (Sb (copies K X))} {H : NFlag n (Sb (copies K Y))}
    {f : K → Mor X Y} (l : Loss (bipro.map f) G H k) (e : K ≃ I × J) :
    Loss (bipro.map (fun i => bipro.map (fun j => f (e.symm (i,j))))) (G.group e) (H.group e) k := by
  apply Loss.group l
  intro a b i j
  by_cases h : a = i
  · subst a
    by_cases h : b = j
    · subst b; simp
    rw [entry_map_ne _ (by simpa using h), entry_map, entry_map_ne _ h]
  · rw [entry_map_ne _ (by simp [h]), entry_map_ne _ h, entry_zero]

theorem feed_switch [Measured A] [QLinear A] [Nonempty J] (t : Feed I X)
    (h : ∀ a b, F.MatLoss (units J a b) k)
    (free : ∀ i, Loss (bipro.map (fun _ => t.act i)) F F 0) :
    F.switchRms ≤ (F.feed t).switchRms + 4 * k := by
  let o := WellOrderingRel.isWellOrder.linearOrder (α := I)
  obtain ⟨i,-⟩ := t.unit
  have l := (F.close_units o i h).feed t
  rw [feed_replicate _ _ (fun j => ((free j).map_group _).head_map _ _)] at l
  linarith only [F.head_switch o i h, l.symm.switch]

end OAI.NumberTheory.Langlands.NFlag

