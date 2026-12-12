module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TIndex
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Multiplicity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Function Filter

section
variable (q : Nat.Primes)

def depthEmbed : GLAd.Away {q} × GLq.K q →* GLAd :=
  (GLAd.splitHere q).symm.toMonoidHom.comp
    ((MonoidHom.id _).prodMap (GLq.K q).subtype)

lemma depthEmbed_split (x) :
    depthEmbed q x = (GLAd.splitHere q).symm (x.1, x.2.val) := rfl

lemma depthEmbed_apply (x) :
    depthEmbed q x = x.1.val * GLAd.single q x.2 :=
  GLAd.splitHere_symm ..

@[simp] lemma depthEmbed_away (g) : depthEmbed q (g, 1) = g.val := by
  simp [depthEmbed_apply]

@[simp] lemma depthEmbed_here (k) : depthEmbed q (1, k) = GLAd.single q k := by
  simp [depthEmbed_apply]

@[simp] lemma depthEmbed_eq (x) : depthEmbed q x q = x.2 := by
  rw [depthEmbed_split, ← GLAd.splitHere_snd q, ContinuousMulEquiv.apply_symm_apply]

lemma depthEmbed_cont : Continuous (depthEmbed q) :=
  (GLAd.splitHere q).symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
end

variable {q : Nat.Primes} {d : ℕ}

@[reducible] instance : LvlIndex (DLvl q d) where
  lvl := DLvl.lvl
  mono := DLvl.lvl_mono

@[reducible] instance : LvlGroup (DLvl q d) (GLAd.Away {q} × GLq.K q) where
  embed := depthEmbed q
  cont := depthEmbed_cont q
  eventual m g := m.eventually_dom (by rw [depthEmbed_eq]; exact g.2.2)

@[simp] lemma LvlIndex.lvl_dlvl (m : DLvl q d) : lvl m = m.lvl := rfl
@[simp] lemma LvlGroup.embed_dlvl : embed (DLvl q d) = depthEmbed q := rfl

abbrev DSys (q : Nat.Primes) (d : ℕ) := MovSys (DLvl q d)

variable {B : Type*} [Group B]

namespace MovSys

section
variable (s : DSys q d) (a : s.Extra B)

/-- Colimit with extra action, right-associating the product of groups. -/
abbrev colimExtra : Rep ℂ (GLAd.Away {q} × GLq.K q × B) :=
  (s.extended a).pull MulEquiv.prodAssoc.symm.toMonoidHom

lemma colimExtra_ρ (g k b) : (s.colimExtra a).ρ (g, k, b) = (s.extended a).ρ ((g, k), b) := rfl

lemma colimExtra_plain (g k) : (s.colimExtra a).ρ (g, k, 1) = s.colim.ρ (g, k) :=
  s.extended_one_right a _

lemma colimExtra_incl {i j : DLvl q d} (g k b) (h : Dom i j (depthEmbed q (g, k))) (x : s.V i) :
    (s.colimExtra a).ρ (g, k, b) (s.incl i x) = s.incl j (s.act h (a.r i b x)) :=
  s.extended_incl a (g, k) b h x

lemma ρ_away_incl {i j : DLvl q d} (g : GLAd.Away {q}) (h : Dom i j g) (x : s.V i) :
    s.colim.ρ (g, 1) (s.incl i x) = s.incl j (s.act h x) := by
  have h' : Dom i j (depthEmbed q (g, 1)) := by rwa [depthEmbed_away]
  rw [s.ρ_incl _ h', s.act_congr h' h (by simp)]

lemma ρ_here_incl (i : DLvl q d) (k : GLq.K q) (x : s.V i) :
    s.colim.ρ (1, k) (s.incl i x) =
      s.incl i (s.act (.k _ ((GLAd.single_mem_K _ _).mpr k.2)) x) := by
  have hk := (GLAd.single_mem_K _ _).mpr k.2
  have h : Dom i i (depthEmbed q (1, k)) := depthEmbed_here q k ▸ Dom.k _ hk
  rw [s.ρ_incl _ h, s.act_congr h (.k _ hk) (by simp)]

lemma ρ_here_fix (k : GLq.K q) (hk : k.val ∈ GLq.Kp q d) :
    s.colim.ρ (1, k) = 1 :=
  s.hom_ext fun _ x => s.ρ_incl_K (1, k) (by
    rwa [LvlGroup.embed_dlvl, LvlIndex.lvl_dlvl, depthEmbed_here, single_mem_K, DLvl.depth]) x

end

/-! ## Restriction from the system of all levels -/

universe u
variable (s : MovSys.{u} Lvl) (q : Nat.Primes) (d : ℕ)

abbrev depth : DSys.{u} q d where
  V i := s.V i
  act h := s.act h
  act_K i _ := s.act_K i
  act_mul := s.act_mul

abbrev Extra.depth {s : MovSys.{u} Lvl} (a : s.Extra B) : (s.depth q d).Extra B where
  r i := a.r i
  comm h := a.comm h

def fromDepth : (s.depth q d).colim.Hom' (s.colim.pull (depthEmbed q)) :=
  (s.depth q d).inter (fun m => s.incl m)
    (fun g h x => (s.ρ_incl (depthEmbed q g) h x).symm)

@[simp] lemma fromDepth_incl (m : DLvl q d) (x : s.V m) :
    s.fromDepth q d ((s.depth q d).incl m x) = s.incl m x := rfl

lemma fromDepth_colimExtra (a : s.Extra B) (g k b) (x) :
    s.fromDepth q d (((s.depth q d).colimExtra (a.depth q d)).ρ (g, k, b) x) =
      (s.extended a).ρ (depthEmbed q (g, k), b) (s.fromDepth q d x) := by
  obtain ⟨m, x, rfl⟩ := (s.depth q d).exists_incl x
  obtain ⟨n, h⟩ := (LvlGroup.eventual m (g, k)).exists
  rw [colimExtra_incl _ _ _ _ _ h, fromDepth_incl, fromDepth_incl]
  exact (s.extended_incl a _ b h x).symm

lemma fromDepth_range_le :
    (s.fromDepth q d).toLinearMap.range ≤
      (s.colim.pull (GLAd.single q)).Fixed (GLq.Kp q d) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨m, x, rfl⟩ := (s.depth q d).exists_incl x
  apply (Rep.mem_Fixed _).mpr
  intro k hk
  exact s.ρ_incl_K (GLAd.single q k)
    (show GLAd.single q k ∈ K m by rwa [single_mem_K, m.depth]) x

end MovSys

lemma exists_fixed_depth {π : Rep ℂ GLAd} (h : π.IsSmooth) (x : π)
    (hx : x ∈ (π.pull (GLAd.single q)).Fixed (GLq.Kp q d)) :
    ∃ m : DLvl q d, x ∈ π.Fixed (K m) := by
  obtain ⟨m, _, hm⟩ := K_basis.mem_iff.mp (h x)
  obtain ⟨n, hn, hs⟩ := Lvl.exists_ge_safe q m
  refine ⟨hs.dlvl d, π.mem_Fixed.mpr fun g hg => ?_⟩
  have hg' := (mem_K (hs.setDepth d) g).mp hg
  have he : π.ρ (GLAd.single q (g q)) x = x :=
    (Rep.mem_Fixed _).mp hx (g q) (by simpa using hg' q)
  let g' := g * (GLAd.single q (g q))⁻¹
  have : g' ∈ K n := by
    apply (mem_K ..).mpr
    intro r
    rcases eq_or_ne r q with rfl|hne
    · simp [g', GLAd.single]
    · simpa [g', GLAd.single, hs.depth_setDepth, hne] using hg' r
  rw [show g = g' * GLAd.single q (g q) by simp [g'], map_mul, Module.End.mul_apply, he]
  exact hm (K_anti hn this)

namespace MovSys
variable {s : MovSys Lvl}

lemma range_incl_le (s : MovSys Lvl) (m : Lvl) :
    (s.incl m).range ≤ s.colim.Fixed (K m) := by
  rintro _ ⟨x, rfl⟩
  exact (Rep.mem_Fixed _).mpr fun g hg => s.ρ_incl_K g hg x

/-- Each level computes fixed vectors. -/
structure Full (s : MovSys Lvl) : Prop where
  inj (m) : Injective (s.incl m)
  range (m) : (s.incl m).range = s.colim.Fixed (K m)

lemma Full.fromDepth_injective (h : s.Full) :
    Injective (s.fromDepth q d) := by
  rw [injective_iff_map_eq_zero]
  intro x he
  obtain ⟨m, x, rfl⟩ := (s.depth q d).exists_incl x
  have : x = 0 := h.inj m (he.trans (map_zero _).symm)
  rw [this, map_zero]

lemma Full.fromDepth_range (h : s.Full) :
    (s.fromDepth q d).toLinearMap.range =
      (s.colim.pull (GLAd.single q)).Fixed (GLq.Kp q d) := by
  apply le_antisymm (s.fromDepth_range_le ..)
  intro x hx
  obtain ⟨m, hm⟩ := exists_fixed_depth s.smooth x hx
  rw [← h.range] at hm
  obtain ⟨x, rfl⟩ := hm
  exact ⟨(s.depth q d).incl m x, rfl⟩

/-- Exhibit the full system in a representation. -/
structure Realization (s : MovSys Lvl) (π : Rep ℂ GLAd) where
  ι : ∀ m, s.V m →ₗ[ℂ] π
  comm {m n} {g} (h : Dom m n g) (x) : ι n (s.act h x) = π.ρ g (ι m x)
  inj (m) : Injective (ι m)
  full (m) : π.Fixed (K m) ≤ (ι m).range

namespace Realization
variable {π : Rep ℂ GLAd} (r : s.Realization π)

def map : s.colim.Hom' π := s.inter r.ι fun _ => r.comm

@[simp] lemma map_incl (m x) : r.map (s.incl m x) = r.ι m x := rfl

lemma injective : Injective r.map := by
  rw [injective_iff_map_eq_zero]
  intro x he
  obtain ⟨m, x, rfl⟩ := s.exists_incl x
  have : x = 0 := r.inj m (he.trans (map_zero _).symm)
  rw [this, map_zero]

include r in
lemma sys_full : s.Full where
  inj m _ _ h := r.inj m (congrArg r.map h)
  range m := by
    apply le_antisymm (s.range_incl_le _)
    intro x hx
    have : r.map x ∈ π.Fixed (K m) := (Rep.mem_Fixed _).mpr fun g hg =>
      (r.map.isIntertwining _ _ g x).symm.trans <|
        congrArg _ ((Rep.mem_Fixed _).mp hx g hg)
    obtain ⟨y, hy⟩ := r.full m this
    exact ⟨y, r.injective hy⟩

lemma bijective (h : π.IsSmooth) : Bijective r.map := by
  refine ⟨r.injective, fun x => ?_⟩
  obtain ⟨m, _, hm⟩ := K_basis.mem_iff.mp (h x)
  have hx : x ∈ π.Fixed (K m) := π.mem_Fixed.mpr fun _ hg => hm hg
  obtain ⟨y, hy⟩ := r.full m hx
  exact ⟨s.incl m y, hy⟩

def equiv (h : π.IsSmooth) : s.colim.Equiv' π := r.map.ofBijective (r.bijective h)

@[simp] lemma equiv_incl (h : π.IsSmooth) (m x) :
    r.equiv h (s.incl m x) = r.ι m x := rfl

end Realization
end MovSys
end OAI.NumberTheory.Transcendence.Modularity.LLC
